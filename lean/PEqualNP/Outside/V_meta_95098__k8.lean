import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95098__k8

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_start (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_start gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_start gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.inputs.length ≤ 2

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def reads (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

theorem reads_le (g : Gate) : (reads g).length ≤ g.inputs.length := by
  cases h : g.op <;> simp [reads, h, Nat.min_le_right]

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  ((reads g).map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ reads g, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem eval_congr_reads (g : Gate) (w w' : List Bool)
    (h : ∀ a ∈ reads g, w.getD a false = w'.getD a false) :
    g.op.eval (g.inputs.map fun a => w.getD a false) =
      g.op.eval (g.inputs.map fun a => w'.getD a false) := by
  by_cases hn : g.op = .not
  · rw [hn]
    cases hi : g.inputs with
    | nil => simp [GateOp.eval, hi]
    | cons a l =>
      have ha := h a (by simp [reads, hn, hi])
      change (!w.getD a false) = !w'.getD a false
      rw [ha]
  · have he : g.inputs.map (fun a => w.getD a false) =
        g.inputs.map (fun a => w'.getD a false) := by
      apply List.map_congr_left
      intro a ha
      exact h a (by cases ho : g.op <;> simp_all [reads])
    rw [he]

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      apply eval_congr_reads
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ (reads g).toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ (reads g).toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) (le_trans (reads_le g) hg)) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ (reads g).toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self) h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem getD_take_eq (C : Circuit) (n k w : Nat)
    (hk : k ≤ C.gates.length) (hw : w < n + k) (x : Fin n → Bool) :
    (C.wires (List.ofFn x)).getD w false =
      (wiresFrom (C.gates.take k) (List.ofFn x)).getD w false := by
  change (wiresFrom C.gates (List.ofFn x)).getD w false = _
  conv_lhs => rw [← List.take_append_drop k C.gates]
  rw [wiresFrom_append]
  apply getD_wiresFrom
  rw [length_wiresFrom]
  simpa [List.length_take, Nat.min_eq_left hk] using hw

theorem wire_support (C : Circuit) (n k w : Nat)
    (hk : k ≤ C.gates.length) (hw : w < n + k)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ S : Finset (Fin n), S.card ≤ k + 1 ∧
      ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) →
        (C.wires (List.ofFn x)).getD w false =
          (C.wires (List.ofFn y)).getD w false := by
  let S := (suppsFrom (C.gates.take k) (inputSupps n)).getD w ∅
  refine ⟨S, ?_, ?_⟩
  · have hc := cnt_suppsFrom (C.gates.take k) 0 (inputSupps n)
      (fun g hg => hfan g (List.mem_of_mem_take hg)) cnt_inputs {w}
    simpa only [Finset.singleton_biUnion, Finset.card_singleton, zero_add,
      List.length_take, Nat.min_eq_left hk] using hc
  · intro x y heq
    rw [getD_take_eq C n k w hk hw x, getD_take_eq C n k w hk hw y]
    exact (agree_wiresFrom x y (C.gates.take k) _ _ _ (agree_inputs x y)).2.2 w heq

theorem wire_essential_bound (C : Circuit) (n k w : Nat)
    (hk : k ≤ C.gates.length) (hw : w < n + k)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (E : Finset (Fin n))
    (hsens : ∀ i ∈ E, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧
        (C.wires (List.ofFn x)).getD w false ≠
          (C.wires (List.ofFn y)).getD w false) :
    E.card ≤ k + 1 := by
  obtain ⟨S, hcard, hdep⟩ := wire_support C n k w hk hw hfan
  apply le_trans (Finset.card_le_card (t := S) ?_) hcard
  intro i hi
  by_contra hni
  obtain ⟨x, y, hxy, hne⟩ := hsens i hi
  apply hne (hdep x y ?_)
  intro j hj
  apply hxy j
  intro hji
  subst j
  exact hni hj

def RO (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ Q : Finset (Fin n) → ((Fin n → Bool) → Bool) → Prop,
    (∀ i : Fin n, Q {i} (fun x => x i)) →
    (∀ A B a b, Disjoint A B → Q A a → Q B b →
      Q (A ∪ B) (fun x => a x && b x) ∧ Q (A ∪ B) (fun x => a x || b x)) → Q S f

theorem ro_leaf (i : Fin n) : RO {i} (fun x => x i) := fun _ hl _ => hl i

theorem ro_and {A B : Finset (Fin n)} {a b : (Fin n → Bool) → Bool}
    (hd : Disjoint A B) (ha : RO A a) (hb : RO B b) :
    RO (A ∪ B) (fun x => a x && b x) :=
  fun Q hl hj => (hj A B a b hd (ha Q hl hj) (hb Q hl hj)).1

theorem ro_or {A B : Finset (Fin n)} {a b : (Fin n → Bool) → Bool}
    (hd : Disjoint A B) (ha : RO A a) (hb : RO B b) :
    RO (A ∪ B) (fun x => a x || b x) :=
  fun Q hl hj => (hj A B a b hd (ha Q hl hj) (hb Q hl hj)).2

def Fam (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool) (W : Finset ℕ) : Prop :=
  (∀ w ∈ W, RO (L.getD w ∅) (F w)) ∧
  (∀ w ∈ W, ∀ v ∈ W, w ≠ v → Disjoint (L.getD w ∅) (L.getD v ∅))

def Tight (t : ℕ) (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card = t + W.card → Fam L F W

theorem tight_inputs : Tight 0 (inputSupps n) (fun j x => (List.ofFn x).getD j false) := by
  intro W heq
  have hvalid : ∀ j ∈ W, j < n := by
    intro j hj
    by_contra hn
    have hz : (inputSupps n).getD j ∅ = ∅ :=
      List.getD_eq_default _ _ (by simp [inputSupps]; omega)
    have he := heq
    rw [← Finset.insert_erase hj, Finset.biUnion_insert, hz, Finset.empty_union] at he
    rw [Finset.insert_erase hj] at he
    have hc := cnt_inputs (n := n) (W.erase j)
    have hcard := Finset.card_erase_add_one hj
    omega
  constructor
  · intro j hj
    have hv := hvalid j hj
    have hs : (inputSupps n).getD j ∅ = {⟨j, hv⟩} := by simp [inputSupps, hv]
    have hf : (fun x : Fin n → Bool => (List.ofFn x).getD j false) = (fun x => x ⟨j,hv⟩) := by
      funext x; simp [hv]
    rw [hs]
    change RO {⟨j,hv⟩} (fun x : Fin n → Bool => (List.ofFn x).getD j false)
    rw [hf]
    exact ro_leaf _
  · intro j hj k hk hne
    have hjn := hvalid j hj
    have hkn := hvalid k hk
    simpa [inputSupps, hjn, hkn, Fin.ext_iff] using hne

theorem union_step (L : List (Finset (Fin n))) (g : Gate) (W : Finset ℕ)
    (hW : L.length ∈ W) :
    (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅) =
      ((W.erase L.length ∪ (reads g).toFinset).biUnion fun j => L.getD j ∅) := by
  ext i
  constructor
  · intro hi
    rw [Finset.mem_biUnion] at hi ⊢
    obtain ⟨j, hjW, hij⟩ := hi
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hij
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
      exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
    · rw [getD_snoc_ne _ _ _ _ hjl] at hij
      exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
  · intro hi
    obtain ⟨j,hj,hi⟩ := Finset.mem_biUnion.mp hi
    rcases Finset.mem_union.mp hj with hj | hj
    · refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_of_mem_erase hj, ?_⟩
      rw [getD_snoc_ne _ _ _ _ (Finset.ne_of_mem_erase hj)]
      exact hi
    · refine Finset.mem_biUnion.mpr ⟨L.length,hW,?_⟩
      rw [getD_snoc_eq]
      exact (mem_gateSupp L g i).mpr ⟨j,List.mem_toFinset.mp hj,hi⟩

theorem binary_of_reads (g : Gate)
    (ho : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hlen : g.inputs.length ≤ 2) (hcard : (reads g).toFinset.card = 2) :
    ∃ a b, g.inputs = [a,b] ∧ a ≠ b ∧ (g.op = .and ∨ g.op = .or) := by
  have hn : g.op ≠ .not := by
    intro hn
    have hc := List.toFinset_card_le (reads g)
    have hl : (reads g).length ≤ 1 := by simp [reads,hn]
    omega
  have hop : g.op = .and ∨ g.op = .or := by rcases ho with h | h | h <;> simp_all
  have hr : reads g = g.inputs := by rcases hop with h | h <;> simp [reads,h]
  rw [hr] at hcard
  rcases hi : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp [hi] at hcard
  · simp [hi] at hcard
  · refine ⟨a,b,rfl,?_,hop⟩
    intro hab
    simp [hi,hab] at hcard
  · simp [hi] at hlen

def nextF (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool) (g : Gate)
    (j : ℕ) (x : Fin n → Bool) : Bool :=
  if j = L.length then g.op.eval (g.inputs.map fun a => F a x) else F j x

theorem tight_step (t : ℕ) (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool)
    (g : Gate) (ho : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hlen : g.inputs.length ≤ 2)
    (hc : Cnt t L) (ht : Tight t L F) :
    Tight (t+1) (L ++ [gateSupp L g]) (nextF L F g) := by
  intro W heq
  have hW : L.length ∈ W := by
    by_contra hn
    have hU : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅) =
        (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun h => hn (h ▸ hj))
    rw [hU] at heq
    have := hc W
    omega
  let E := W.erase L.length
  let B := (reads g).toFinset
  let P := E ∪ B
  have hEc : E.card+1 = W.card := Finset.card_erase_add_one hW
  have hBc : B.card ≤ 2 := le_trans (List.toFinset_card_le _) (le_trans (reads_le g) hlen)
  have hPc : P.card ≤ E.card + B.card := Finset.card_union_le _ _
  have hU : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅) =
      (P.biUnion fun j => L.getD j ∅) := union_step L g W hW
  rw [hU] at heq
  have hcP := hc P
  have hB2 : B.card = 2 := by omega
  have hPexact : P.card = E.card + B.card := by omega
  have hTexact : (P.biUnion fun j => L.getD j ∅).card = t + P.card := by omega
  have hEB : Disjoint E B := Finset.card_union_eq_card_add_card.mp hPexact
  obtain ⟨a,b,hin,hab,hop⟩ := binary_of_reads g ho hlen hB2
  have hreads : reads g = [a,b] := by rcases hop with h | h <;> simp [reads,h,hin]
  have haB : a ∈ B := by simp [B,hreads]
  have hbB : b ∈ B := by simp [B,hreads]
  have haP : a ∈ P := Finset.mem_union_right _ haB
  have hbP : b ∈ P := Finset.mem_union_right _ hbB
  have hF := ht P hTexact
  have hEP : E ⊆ P := Finset.subset_union_left
  have hneA : ∀ w ∈ E, w ≠ a := by
    intro w hw hwa; subst w
    exact Finset.disjoint_left.mp hEB hw haB
  have hneB : ∀ w ∈ E, w ≠ b := by
    intro w hw hwb; subst w
    exact Finset.disjoint_left.mp hEB hw hbB
  have hS : gateSupp L g = L.getD a ∅ ∪ L.getD b ∅ := by simp [gateSupp,hreads]
  have hnew : RO (gateSupp L g) (nextF L F g L.length) := by
    rw [hS]
    have hd := hF.2 a haP b hbP hab
    rcases hop with hop | hop
    · have hf : nextF L F g L.length = (fun x => F a x && F b x) := by
        funext x; simp [nextF,hin,hop,GateOp.eval]
      rw [hf]; exact ro_and hd (hF.1 a haP) (hF.1 b hbP)
    · have hf : nextF L F g L.length = (fun x => F a x || F b x) := by
        funext x; simp [nextF,hin,hop,GateOp.eval]
      rw [hf]; exact ro_or hd (hF.1 a haP) (hF.1 b hbP)
  have hother : ∀ w ∈ E, (L ++ [gateSupp L g]).getD w ∅ = L.getD w ∅ :=
    fun w hw => getD_snoc_ne _ _ _ _ (Finset.ne_of_mem_erase hw)
  have hnewdis : ∀ w ∈ E, Disjoint (gateSupp L g) (L.getD w ∅) := by
    intro w hw
    rw [hS,Finset.disjoint_union_left]
    exact ⟨hF.2 a haP w (hEP hw) (hneA w hw).symm,
      hF.2 b hbP w (hEP hw) (hneB w hw).symm⟩
  constructor
  · intro w hw
    by_cases hwk : w = L.length
    · subst w
      rw [getD_snoc_eq]
      exact hnew
    · have hwE : w ∈ E := Finset.mem_erase.mpr ⟨hwk,hw⟩
      rw [hother w hwE]
      have hf : nextF L F g w = F w := by funext x; simp [nextF,hwk]
      rw [hf]
      exact hF.1 w (hEP hwE)
  · intro w hw v hv hne
    by_cases hwk : w = L.length
    · subst w
      have hvE : v ∈ E := Finset.mem_erase.mpr ⟨hne.symm,hv⟩
      rw [getD_snoc_eq,hother v hvE]
      exact hnewdis v hvE
    · have hwE : w ∈ E := Finset.mem_erase.mpr ⟨hwk,hw⟩
      rw [hother w hwE]
      by_cases hvk : v = L.length
      · subst v
        rw [getD_snoc_eq]
        exact (hnewdis w hwE).symm
      · have hvE : v ∈ E := Finset.mem_erase.mpr ⟨hvk,hv⟩
        rw [hother v hvE]
        exact hF.2 w (hEP hwE) v (hEP hvE) hne

theorem tight_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n)))
    (v : (Fin n → Bool) → List Bool), (∀ x, (v x).length = L.length) →
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
    Cnt t L → Tight t L (fun j x => (v x).getD j false) →
    Tight (t+gs.length) (suppsFrom gs L) (fun j x => (wiresFrom gs (v x)).getD j false) := by
  induction gs with
  | nil => intro t L v hv _ hc ht; exact ht
  | cons g gs ih =>
    intro t L v hv hg hc ht
    let v' := fun x : Fin n → Bool => v x ++ [g.op.eval (g.inputs.map fun a => (v x).getD a false)]
    have hv' : ∀ x, (v' x).length = (L ++ [gateSupp L g]).length := by
      intro x; simp [v',hv x]
    have hf : (fun j x => (v' x).getD j false) =
        nextF L (fun j x => (v x).getD j false) g := by
      funext j x
      by_cases hj : j = L.length
      · subst j
        simp only [nextF,ite_true]
        dsimp only [v']
        rw [← hv x,getD_snoc_eq]
      · simp only [nextF,hj,ite_false]
        exact getD_snoc_ne _ _ _ _ (by rw [hv x]; exact hj)
    have hgg := hg g List.mem_cons_self
    have ht' : Tight (t+1) (L ++ [gateSupp L g]) (fun j x => (v' x).getD j false) := by
      rw [hf]
      exact tight_step t L _ g hgg.1 hgg.2 hc ht
    have hres := ih (t+1) (L ++ [gateSupp L g]) v' hv'
      (fun g' h => hg g' (List.mem_cons_of_mem g h)) (cnt_step t L g hgg.2 hc) ht'
    simpa only [List.length_cons,show t+(gs.length+1)=t+1+gs.length by omega,
      suppsFrom,wiresFrom,List.foldl_cons,v'] using hres

theorem wire_read_once (C : Circuit) (n k w : Nat)
    (hk : k ≤ C.gates.length) (hw : w < n+k)
    (hfan : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (E : Finset (Fin n)) (hE : E.card = k+1)
    (hsens : ∀ i ∈ E, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧
      (C.wires (List.ofFn x)).getD w false ≠ (C.wires (List.ofFn y)).getD w false) :
    RO E (fun x => (C.wires (List.ofFn x)).getD w false) := by
  let gs := C.gates.take k
  let L := suppsFrom gs (inputSupps n)
  let S := L.getD w ∅
  have hlen : gs.length = k := by simp [gs,List.length_take,Nat.min_eq_left hk]
  have hfan' : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 :=
    fun g hg => hfan g (List.mem_of_mem_take hg)
  have hc := cnt_suppsFrom gs 0 (inputSupps n) (fun g hg => (hfan' g hg).2) cnt_inputs
  have hSc : S.card ≤ k+1 := by
    have := hc {w}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add,hlen] using this
  have hdep : ∀ x y : Fin n → Bool, (∀ i ∈ S,x i=y i) →
      (C.wires (List.ofFn x)).getD w false = (C.wires (List.ofFn y)).getD w false := by
    intro x y hxy
    rw [getD_take_eq C n k w hk hw x,getD_take_eq C n k w hk hw y]
    exact (agree_wiresFrom x y gs _ _ _ (agree_inputs x y)).2.2 w hxy
  have hsub : E ⊆ S := by
    intro i hi
    by_contra hni
    obtain ⟨x,y,hxy,hne⟩ := hsens i hi
    apply hne (hdep x y ?_)
    intro j hj
    exact hxy j (fun h => hni (h ▸ hj))
  have hES : E = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hT := tight_suppsFrom gs 0 (inputSupps n) (fun x => List.ofFn x)
    (fun x => by simp [inputSupps]) hfan' cnt_inputs tight_inputs
  have heq : (({w} : Finset ℕ).biUnion fun j => L.getD j ∅).card = (0+gs.length)+({w} : Finset ℕ).card := by
    have hS : S.card = k+1 := by rw [←hES]; exact hE
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add,hlen] using hS
  have hR := (hT {w} heq).1 w (Finset.mem_singleton_self w)
  change RO S _ at hR
  rw [←hES] at hR
  have hf : (fun x : Fin n → Bool => (wiresFrom gs (List.ofFn x)).getD w false) =
      (fun x => (C.wires (List.ofFn x)).getD w false) := by
    funext x; exact (getD_take_eq C n k w hk hw x).symm
  change RO E (fun x : Fin n → Bool => (wiresFrom gs (List.ofFn x)).getD w false) at hR
  rw [hf] at hR
  exact hR

def stepCost (g : Gate) : ℕ := match g.op with | .not => 0 | _ => 1

theorem reads_le_cost (g : Gate) (hg : g.inputs.length ≤ 2) : (reads g).length ≤ stepCost g + 1 := by
  cases h : g.op <;> simp [reads, stepCost, h, hg]

theorem cnt_step_cost (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + stepCost g) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ (reads g).toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ (reads g).toFinset).card ≤ (W.card - 1) + (stepCost g + 1) := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) (reads_le_cost g hg)) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ (reads g).toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

def totalCost : List Gate → ℕ
  | [] => 0
  | g :: gs => stepCost g + totalCost gs

def notCount : List Gate → ℕ
  | [] => 0
  | g :: gs => (1 - stepCost g) + notCount gs

theorem costPlusNot (gs : List Gate) : totalCost gs + notCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [totalCost, notCount, stepCost, h] <;> omega

theorem cnt_suppsFrom_cost (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + totalCost gs) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + stepCost g) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem g hg'))
      (cnt_step_cost t L g (hok g List.mem_cons_self) h)
    simpa only [totalCost, Nat.add_assoc, suppsFrom, List.foldl_cons] using this

theorem ess_cost (c : Circuit) (n : ℕ) (hfan : ∀ g ∈ c.gates, Ok g)
    (E : Finset (Fin n)) (hsens : ∀ i ∈ E, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧ c.eval (List.ofFn x) ≠ c.eval (List.ofFn y)) :
    E.card ≤ totalCost c.gates + 1 := by
  let S := (suppsFrom c.gates (inputSupps n)).getD c.output ∅
  have hc := cnt_suppsFrom_cost c.gates 0 (inputSupps n) hfan cnt_inputs
  have hcard : S.card ≤ totalCost c.gates + 1 := by
    have := hc {c.output}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add] using this
  apply le_trans (Finset.card_le_card (t := S) ?_) hcard
  intro i hi
  by_contra hni
  obtain ⟨x, y, hxy, hne⟩ := hsens i hi
  apply hne
  have hdep := (agree_wiresFrom x y c.gates _ _ _ (agree_inputs x y)).2.2 c.output
  exact hdep (fun j hj => hxy j (fun e => by subst j; exact hni hj))

theorem noNot_of_zero (gs : List Gate) (h : notCount gs = 0) :
    ∀ g ∈ gs, g.op ≠ .not := by
  induction gs with
  | nil => simp
  | cons a l ih =>
    intro g hg
    have ha : a.op ≠ .not := by
      intro e; simp [notCount, stepCost, e] at h
    rcases List.mem_cons.1 hg with e | hm
    · simpa [e] using ha
    · have hz : notCount l = 0 := by
        have hs : (1 - stepCost a) + notCount l = 0 := h
        omega
      exact ih hz g hm

theorem uniqueNot (gs : List Gate) (h : notCount gs = 1) :
    ∃ a g b, gs = a ++ g :: b ∧ g.op = .not ∧
      (∀ v ∈ a, v.op ≠ .not) ∧ (∀ v ∈ b, v.op ≠ .not) := by
  induction gs with
  | nil => simp [notCount] at h
  | cons g gs ih =>
    by_cases hg : g.op = .not
    · have hz : notCount gs = 0 := by simp [notCount, stepCost, hg] at h; omega
      exact ⟨[],g,gs,rfl,hg,by simp,noNot_of_zero gs hz⟩
    · have hgcost : stepCost g = 1 := by cases e : g.op <;> simp_all [stepCost]
      have h' : notCount gs = 1 := by simpa [notCount, hgcost] using h
      obtain ⟨a,v,b,heq,hv,ha,hb⟩ := ih h'
      refine ⟨g :: a,v,b,by simp [heq],hv,?_,hb⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hr
      · exact hg
      · exact ha w hr
end PEqualNP.Outside.V_meta_95098__k8

namespace PEqualNP.Outside.V_meta_95098__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def WireLE (w w' : List Bool) : Prop :=
  ∀ j, w.getD j false = true → w'.getD j false = true

theorem wireLE_snoc {w w' : List Bool} {a b : Bool} (h : WireLE w w') (hlen : w.length = w'.length)
    (hab : a = true → b = true) : WireLE (w ++ [a]) (w' ++ [b]) := by
  intro j hj
  by_cases he : j = w.length
  · subst j
    rw [getD_snoc_eq] at hj
    rw [hlen,getD_snoc_eq]
    exact hab hj
  · rw [getD_snoc_ne _ _ _ _ he] at hj
    rw [getD_snoc_ne _ _ _ _ (by simpa only [← hlen] using he)]
    exact h j hj

theorem mono_gate {w w' : List Bool} (h : WireLE w w') (g : Gate) (hg : g.op = .and ∨ g.op = .or) :
    g.op.eval (g.inputs.map fun i => w.getD i false) = true →
      g.op.eval (g.inputs.map fun i => w'.getD i false) = true := by
  rcases hg with ha | ho
  · rw [ha]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    rintro H _ ⟨i, hi, rfl⟩
    exact h i (H _ ⟨i,hi,rfl⟩)
  · rw [ho]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨_,⟨i,hi,rfl⟩,ht⟩
    exact ⟨_,⟨i,hi,rfl⟩,h i ht⟩

theorem pure_wiresFrom (gs : List Gate) : ∀ {w w' : List Bool}, WireLE w w' →
    w.length = w'.length →
    (∀ g ∈ gs, g.op = .and ∨ g.op = .or) → WireLE (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro w w' h _ _; exact h
  | cons g gs ih =>
    intro w w' h hlen hp
    change WireLE (wiresFrom gs (w ++ [_])) (wiresFrom gs (w' ++ [_]))
    exact ih (wireLE_snoc h hlen (mono_gate h g (hp g List.mem_cons_self)))
      (by simp [hlen]) (fun v hv => hp v (List.mem_cons_of_mem _ hv))

theorem input_wireLE {n : ℕ} (x y : Fin n → Bool) (h : ∀ j, x j = true → y j = true) :
    WireLE (List.ofFn x) (List.ofFn y) := by
  intro j hj
  by_cases hn : j < n
  · simpa [hn] using h ⟨j, hn⟩ (by simpa [hn] using hj)
  · simp [List.getD_eq_default, hn] at hj

theorem negative_requires_not (c : Circuit) {n : ℕ} (x y : Fin n → Bool)
    (hs : ∀ j, x j = true → y j = true) (hx : c.eval (List.ofFn x) = true)
    (hy : c.eval (List.ofFn y) = false) (hf : ∀ g ∈ c.gates, g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    1 ≤ notCount c.gates := by
  by_contra! h
  have hz : notCount c.gates = 0 := by omega
  have hp : ∀ g ∈ c.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    rcases hf g hg with ha | ho | hn
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (noNot_of_zero c.gates hz g hg hn).elim
  have hm := pure_wiresFrom c.gates (input_wireLE x y hs) (by simp) hp c.output hx
  exact Bool.false_ne_true (hy.symm.trans hm)

theorem unique_not_gate_sens (a b : List Gate) (g : Gate) (o : ℕ) {n : ℕ} (x y : Fin n → Bool)
    (hs : ∀ j, x j = true → y j = true)
    (hx : (Circuit.mk (a ++ g :: b) o).eval (List.ofFn x) = true)
    (hy : (Circuit.mk (a ++ g :: b) o).eval (List.ofFn y) = false)
    (ha : ∀ v ∈ a, v.op = .and ∨ v.op = .or) (hb : ∀ v ∈ b, v.op = .and ∨ v.op = .or) (hg : g.op = .not) :
    ∃ j, g.inputs.head? = some j ∧ (Circuit.mk a j).eval (List.ofFn x) ≠
      (Circuit.mk a j).eval (List.ofFn y) := by
  let wx := wiresFrom a (List.ofFn x)
  let wy := wiresFrom a (List.ofFn y)
  have hm : WireLE wx wy := pure_wiresFrom a (input_wireLE x y hs) (by simp) ha
  have hl : wx.length = wy.length := by simp [wx,wy,length_wiresFrom]
  have hne : g.op.eval (g.inputs.map fun j => wx.getD j false) ≠
      g.op.eval (g.inputs.map fun j => wy.getD j false) := by
    intro he
    have hn : WireLE (wx ++ [g.op.eval (g.inputs.map fun j => wx.getD j false)])
        (wy ++ [g.op.eval (g.inputs.map fun j => wy.getD j false)]) :=
      wireLE_snoc hm hl (fun hk => by rw [← he]; exact hk)
    have hf := pure_wiresFrom b hn (by simp [hl]) hb o
    change (wiresFrom (a ++ g :: b) (List.ofFn x)).getD o false = true at hx
    change (wiresFrom (a ++ g :: b) (List.ofFn y)).getD o false = false at hy
    rw [wiresFrom_append] at hx hy
    exact Bool.false_ne_true (hy.symm.trans (hf hx))
  rw [hg] at hne
  cases hi : g.inputs with
  | nil => simp [hi, GateOp.eval] at hne
  | cons j rest =>
    refine ⟨j,by simp,?_⟩
    intro he
    have hv : wx.getD j false = wy.getD j false := he
    apply hne
    rw [hi]
    change (!wx.getD j false) = !wy.getD j false
    exact congrArg Bool.not hv

end PEqualNP.Outside.V_meta_95098__k8

namespace PEqualNP.Outside.V_meta_95098__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem read_once_complement_of_severe_negative (c : Circuit)
    (hsize : c.gates.length ≤ 7) (hfan : FanInTwo c)
    (hneg : ∀ i : Fin 7, ∃ x y : Fin 7 → Bool,
      (∀ j, x j = true → y j = true) ∧ (∀ j, j ≠ i → x j = y j) ∧
        c.eval (List.ofFn x) = true ∧ c.eval (List.ofFn y) = false) :
    RO (Finset.univ : Finset (Fin 7)) (fun x => !(c.eval (List.ofFn x))) := by
  have hallowed : ∀ g ∈ c.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g h
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hfan g h
  have hsens : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∃ x y : Fin 7 → Bool,
      (∀ j, j ≠ i → x j = y j) ∧ c.eval (List.ofFn x) ≠ c.eval (List.ofFn y) := by
    intro i _
    obtain ⟨x,y,_,hxy,hx,hy⟩ := hneg i
    exact ⟨x,y,hxy,by rw [hx,hy]; decide⟩
  have hc := ess_cost c 7 (fun g h => (hallowed g h).2) Finset.univ hsens
  have hcard : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  rw [hcard] at hc
  obtain ⟨x0,y0,xy0,_,hx0,hy0⟩ := hneg 0
  have hn := negative_requires_not c x0 y0 xy0 hx0 hy0 (fun g h => (hallowed g h).1)
  have hcnot : notCount c.gates = 1 := by have := costPlusNot c.gates; omega
  obtain ⟨a,g,b,heq,hg,ha,hb⟩ := uniqueNot c.gates hcnot
  have hpureA : ∀ v ∈ a, v.op = .and ∨ v.op = .or := by
    intro w hw
    have H := (hallowed w (by rw [heq]; exact List.mem_append.2 (Or.inl hw))).1
    rcases H with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (ha w hw h).elim
  have hpureB : ∀ v ∈ b, v.op = .and ∨ v.op = .or := by
    intro w hw
    have H := (hallowed w (by rw [heq]; exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hw)))).1
    rcases H with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hb w hw h).elim
  have all_inputs : ∀ i : Fin 7, ∃ j x y, g.inputs.head? = some j ∧
      (∀ k, k ≠ i → x k = y k) ∧
      (Circuit.mk a j).eval (List.ofFn x) ≠ (Circuit.mk a j).eval (List.ofFn y) := by
    intro i
    obtain ⟨x,y,xy,hd,hx,hy⟩ := hneg i
    have hhx : (Circuit.mk (a ++ g :: b) c.output).eval (List.ofFn x) = true := by
      simpa only [Circuit.eval,Circuit.wires,heq] using hx
    have hhy : (Circuit.mk (a ++ g :: b) c.output).eval (List.ofFn y) = false := by
      simpa only [Circuit.eval,Circuit.wires,heq] using hy
    obtain ⟨j,hj,hd'⟩ := unique_not_gate_sens a b g c.output x y xy hhx hhy hpureA hpureB hg
    exact ⟨j,x,y,hj,hd,hd'⟩
  obtain ⟨j,_,_,hj,_,_⟩ := all_inputs 0
  have hpre : ∀ i ∈ (Finset.univ : Finset (Fin 7)), ∃ x y : Fin 7 → Bool,
      (∀ k, k ≠ i → x k = y k) ∧ (Circuit.mk a j).eval (List.ofFn x) ≠
      (Circuit.mk a j).eval (List.ofFn y) := by
    intro i hi
    obtain ⟨k,x,y,hk,hd,hn⟩ := all_inputs i
    have hkj : k = j := Option.some.inj (hk.symm.trans hj)
    subst k
    exact ⟨x,y,hd,hn⟩
  have haFan : ∀ v ∈ a, (v.op = .and ∨ v.op = .or ∨ v.op = .not) ∧ v.inputs.length ≤ 2 :=
    fun v hv => hallowed v (by rw [heq]; exact List.mem_append.2 (Or.inl hv))
  have hca := ess_cost (Circuit.mk a j) 7 (fun v hv => (haFan v hv).2) Finset.univ hpre
  rw [hcard] at hca
  change 7 ≤ totalCost a + 1 at hca
  have hlen : a.length + (b.length + 1) ≤ 7 := by
    simpa only [heq, List.length_append, List.length_cons] using hsize
  have ha6 : a.length = 6 := by have := costPlusNot a; omega
  have hb0 : b = [] := List.length_eq_zero_iff.1 (by omega)
  subst b
  have jvalid : j < 7 + a.length := by
    by_contra! hn'
    obtain ⟨x,y,_,hne⟩ := hpre 0 (Finset.mem_univ _)
    apply hne
    change (wiresFrom a (List.ofFn x)).getD j false = (wiresFrom a (List.ofFn y)).getD j false
    rw [List.getD_eq_default _ _ (by rw [length_wiresFrom]; simpa using hn'),
        List.getD_eq_default _ _ (by rw [length_wiresFrom]; simpa using hn')]
  have haro := wire_read_once (Circuit.mk a j) 7 a.length j le_rfl jvalid haFan Finset.univ
    (by rw [hcard,ha6]) hpre
  have ovalid : c.output < 7 + (a.length + 1) := by
    by_contra! h
    have hfalse : c.eval (List.ofFn x0) = false := by
      change (wiresFrom c.gates (List.ofFn x0)).getD c.output false = false
      apply List.getD_eq_default
      rw [length_wiresFrom]
      simpa [heq] using h
    exact Bool.false_ne_true (hfalse.symm.trans hx0)
  have ho : c.output = 7 + a.length := by
    by_contra hm
    have hlt : c.output < 7 + a.length := by omega
    have hh : ∀ x : Fin 7 → Bool, c.eval (List.ofFn x) =
        (wiresFrom a (List.ofFn x)).getD c.output false := by
      intro x
      change (wiresFrom c.gates (List.ofFn x)).getD c.output false = _
      rw [heq, wiresFrom_append]
      change ((wiresFrom a (List.ofFn x)) ++ [_]).getD c.output false = _
      exact getD_snoc_ne _ _ _ _ (by rw [length_wiresFrom]; simp; omega)
    rw [hh] at hx0 hy0
    have hh' := pure_wiresFrom a (input_wireLE x0 y0 xy0) (by simp) hpureA c.output hx0
    exact Bool.false_ne_true (hy0.symm.trans hh')
  have hr : ∀ x : Fin 7 → Bool, c.eval (List.ofFn x) = !((Circuit.mk a j).eval (List.ofFn x)) := by
    intro x
    change (wiresFrom c.gates (List.ofFn x)).getD c.output false = _
    rw [heq,wiresFrom_append,ho]
    have hL : (wiresFrom a (List.ofFn x)).length = 7 + a.length := by simp [length_wiresFrom]
    rw [← hL]
    change ((wiresFrom a (List.ofFn x)) ++ [_]).getD (wiresFrom a (List.ofFn x)).length false = _
    rw [getD_snoc_eq, hg]
    cases hI : g.inputs with
    | nil => simp [hI] at hj
    | cons k rest =>
      have hkj : k = j := by simpa [hI] using hj
      subst k
      rfl
  have eqfun : (fun x : Fin 7 → Bool => !(c.eval (List.ofFn x))) =
      (fun x : Fin 7 → Bool => (Circuit.mk a j).eval (List.ofFn x)) := by
    funext x
    rw [hr, Bool.not_not]
  rw [eqfun]
  exact haro

end PEqualNP.Outside.V_meta_95098__k8

namespace PEqualNP.Outside.V_meta_95098__k8
open PEqualNP.CircuitLowerBounds

def setBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) (j : Fin n) : Bool :=
  if j = i then b else x j

def Depends {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ u v, (∀ i ∈ S, u i = v i) → f u = f v

theorem depends_set {n : ℕ} {S : Finset (Fin n)} {f : (Fin n → Bool) → Bool}
    (h : Depends S f) (u : Fin n → Bool) (i : Fin n) (b : Bool) (hi : i ∉ S) :
    f (setBit u i b) = f u := by
  apply h
  intro j hj
  have hne : j ≠ i := fun h => hi (h ▸ hj)
  simp [setBit,hne]

def NoCross {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (u v : Fin n → Bool) (p q : Fin n), p ≠ q →
    f u = true → f v = false →
    f (setBit u p false) = false → f (setBit u q false) = false →
    f (setBit v p true) = true → f (setBit v q true) = true → False

theorem noCrossAndLeft {n : ℕ} {A B : Finset (Fin n)} {a b : (Fin n → Bool) → Bool}
    (hd : Disjoint A B) (da : Depends A a) (db : Depends B b) (na : NoCross a)
    (u v : Fin n → Bool) (p q : Fin n) (hpq : p ≠ q)
    (ua : a u = true) (ub : b u = true) (va : a v = false)
    (up : (a (setBit u p false) && b (setBit u p false)) = false)
    (uq : (a (setBit u q false) && b (setBit u q false)) = false)
    (vp : a (setBit v p true) = true) (vq : a (setBit v q true) = true) : False := by
  have hmem : ∀ i, a (setBit v i true) = true → i ∈ A := by
    intro i hi
    by_contra hn
    rw [depends_set da v i true hn, va] at hi
    contradiction
  have hp := hmem p vp
  have hq := hmem q vq
  have hp' : p ∉ B := fun h => Finset.disjoint_left.1 hd hp h
  have hq' : q ∉ B := fun h => Finset.disjoint_left.1 hd hq h
  rw [depends_set db u p false hp',ub] at up
  rw [depends_set db u q false hq',ub] at uq
  exact na u v p q hpq ua va (by simpa using up) (by simpa using uq) vp vq

theorem noCrossOrLeft {n : ℕ} {A B : Finset (Fin n)} {a b : (Fin n → Bool) → Bool}
    (hd : Disjoint A B) (da : Depends A a) (db : Depends B b) (na : NoCross a)
    (u v : Fin n → Bool) (p q : Fin n) (hpq : p ≠ q)
    (ua : a u = true) (va : a v = false) (vb : b v = false)
    (up : a (setBit u p false) = false) (uq : a (setBit u q false) = false)
    (vp : (a (setBit v p true) || b (setBit v p true)) = true)
    (vq : (a (setBit v q true) || b (setBit v q true)) = true) : False := by
  have hmem : ∀ i, a (setBit u i false) = false → i ∈ A := by
    intro i hi
    by_contra hn
    rw [depends_set da u i false hn,ua] at hi
    contradiction
  have hp := hmem p up
  have hq := hmem q uq
  have hp' : p ∉ B := fun h => Finset.disjoint_left.1 hd hp h
  have hq' : q ∉ B := fun h => Finset.disjoint_left.1 hd hq h
  rw [depends_set db v p true hp',vb] at vp
  rw [depends_set db v q true hq',vb] at vq
  exact na u v p q hpq ua va up uq (by simpa using vp) (by simpa using vq)

theorem readOnce_noCross {n : ℕ} {S : Finset (Fin n)} {f : (Fin n → Bool) → Bool}
    (h : RO S f) : NoCross f := by
  apply (h (fun S f => Depends S f ∧ NoCross f) ?_ ?_).2
  · intro i
    refine ⟨fun _ _ h => h i (Finset.mem_singleton_self _), ?_⟩
    intro u v p q hpq hu hv hup huq hvp hvq
    have hp : i = p := by
      by_contra hn
      simp [setBit,hn,hu] at hup
    have hq : i = q := by
      by_contra hn
      simp [setBit,hn,hu] at huq
    exact hpq (hp.symm.trans hq)
  · intro A B a b hd ha hb
    have hdep : ∀ x y, (∀ i ∈ A ∪ B, x i = y i) → a x = a y ∧ b x = b y := by
      intro x y h
      exact ⟨ha.1 x y (fun i hi => h i (Finset.mem_union_left _ hi)),
        hb.1 x y (fun i hi => h i (Finset.mem_union_right _ hi))⟩
    constructor
    · refine ⟨?_,?_⟩
      · intro u v h
        obtain ⟨ea,eb⟩ := hdep u v h
        dsimp only; rw [ea,eb]
      · intro u v p q hpq hu hv hup huq hvp hvq
        simp only [Bool.and_eq_true] at hu hvp hvq
        have hv' : a v = false ∨ b v = false := by simpa only [Bool.and_eq_false_iff] using hv
        rcases hv' with hv | hv
        · exact noCrossAndLeft hd ha.1 hb.1 ha.2 u v p q hpq hu.1 hu.2 hv hup huq hvp.1 hvq.1
        · exact noCrossAndLeft hd.symm hb.1 ha.1 hb.2 u v p q hpq hu.2 hu.1 hv
            (by rw [Bool.and_comm]; exact hup) (by rw [Bool.and_comm]; exact huq) hvp.2 hvq.2
    · refine ⟨?_,?_⟩
      · intro u v h
        obtain ⟨ea,eb⟩ := hdep u v h
        dsimp only; rw [ea,eb]
      · intro u v p q hpq hu hv hup huq hvp hvq
        simp only [Bool.or_eq_false_iff] at hv hup huq
        have hu' : a u = true ∨ b u = true := by simpa only [Bool.or_eq_true] using hu
        rcases hu' with hu | hu
        · exact noCrossOrLeft hd ha.1 hb.1 ha.2 u v p q hpq hu hv.1 hv.2 hup.1 huq.1 hvp hvq
        · exact noCrossOrLeft hd.symm hb.1 ha.1 hb.2 u v p q hpq hu hv.2 hv.1 hup.2 huq.2
            (by rw [Bool.or_comm]; exact hvp) (by rw [Bool.or_comm]; exact hvq)

end PEqualNP.Outside.V_meta_95098__k8

namespace PEqualNP.Outside.V_meta_95098__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def f8 (x : Fin 7 → Bool) : Bool := (22706261424695814702640490299119705887 : ℕ).testBit (tableIndex x)
def witness8 : Circuit := ⟨[⟨.and, [0, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [13]⟩],14⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem upper8 : HasCircuitSize 7 f8 8 := by
  refine ⟨witness8, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness8]
  · decide +kernel

def input8 (r : ℕ) (i : Fin 7) : Bool := r.testBit i.val
def bounds8 : Fin 7 → ℕ := ![4, 4, 1, 33, 1, 9, 9]
theorem transitions8 : ∀ i : Fin 7, f8 (input8 (bounds8 i)) = true ∧
    f8 (setBit (input8 (bounds8 i)) i true) = false := by decide +kernel

theorem lower8 (s : ℕ) (hs : HasCircuitSize 7 f8 s) : 8 ≤ s := by
  by_contra! hsmall
  obtain ⟨c, hfan, hsize, hc⟩ := hs
  have hlen : c.gates.length ≤ s := hsize
  have H := read_once_complement_of_severe_negative c (by omega) hfan ?_
  · have heq : (fun x : Fin 7 → Bool => !(c.eval (List.ofFn x))) = (fun x => !(f8 x)) := by
      funext x; rw [hc]
    rw [heq] at H
    have h := readOnce_noCross H (input8 5) (input8 26) 0 2 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact h
  · intro i
    refine ⟨input8 (bounds8 i), setBit (input8 (bounds8 i)) i true, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases h : j = i
      · simp [setBit,h]
      · simpa [setBit,h] using hj
    · intro j hj
      simp [setBit,hj]
    · rw [hc]; exact (transitions8 i).1
    · rw [hc]; exact (transitions8 i).2

end PEqualNP.Outside.V_meta_95098__k8

theorem PEqualNP.Outside.V_meta_95098__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706261424695814702640490299119705887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706261424695814702640490299119705887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_95098__k8.upper8, PEqualNP.Outside.V_meta_95098__k8.lower8⟩
