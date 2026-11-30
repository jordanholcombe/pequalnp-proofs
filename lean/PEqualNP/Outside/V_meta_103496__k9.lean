import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
/- The initial read-once helpers adapt vipox233, L-lib-853 (PR #42978), Apache-2.0.
   Adapted as a standalone proof for this step. -/

namespace PEqualNP.Outside.V_meta_103496__k9


namespace PrivateAnti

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



/-- Read-once positive AND/OR formulas, indexed by their exact leaf set. -/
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

/-- Equality in the fan-in-two input bound forces a positive read-once formula. -/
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
end PrivateAnti

namespace PrivateAnti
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

end PrivateAnti

namespace PrivateAnti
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

end PrivateAnti

namespace PrivateAnti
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

end PrivateAnti

namespace PrivateAnti
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- With only one negation and opposite endpoint values, the circuit computes the
complement of the input to that negation. Positive gates after it cannot help. -/
theorem one_negation_collapse (a b : List Gate) (g : Gate) (o : ℕ) {n : ℕ}
    (ha : ∀ v ∈ a, v.op = .and ∨ v.op = .or) (hb : ∀ v ∈ b, v.op = .and ∨ v.op = .or)
    (hg : g.op = .not)
    (h0 : (Circuit.mk (a ++ g :: b) o).eval (List.ofFn (fun _ : Fin n => false)) = true)
    (h1 : (Circuit.mk (a ++ g :: b) o).eval (List.ofFn (fun _ : Fin n => true)) = false) :
    ∃ j, g.inputs.head? = some j ∧ ∀ x : Fin n → Bool,
      (Circuit.mk (a ++ g :: b) o).eval (List.ofFn x) =
        !((Circuit.mk a j).eval (List.ofFn x)) := by
  obtain ⟨j,hj,_⟩ := unique_not_gate_sens a b g o (fun _ : Fin n => false) (fun _ => true)
    (by simp) h0 h1 ha hb hg
  refine ⟨j,hj,?_⟩
  intro x
  cases h : (Circuit.mk (a ++ g :: b) o).eval (List.ofFn x) with
  | false =>
    obtain ⟨k,hk,hd⟩ := unique_not_gate_sens a b g o (fun _ : Fin n => false) x
      (by simp) h0 h ha hb hg
    have hkj : k = j := Option.some.inj (hk.symm.trans hj)
    subst k
    have m := pure_wiresFrom a (input_wireLE (fun _ : Fin n => false) x (by simp))
      (by simp) ha j
    change (Circuit.mk a j).eval (List.ofFn (fun _ : Fin n => false)) = true →
      (Circuit.mk a j).eval (List.ofFn x) = true at m
    cases e : (Circuit.mk a j).eval (List.ofFn x)
    · exfalso
      apply hd
      cases hz : (Circuit.mk a j).eval (List.ofFn (fun _ : Fin n => false))
      · exact e.symm
      · have H := m hz
        rw [e] at H
        contradiction
    · rfl
  | true =>
    obtain ⟨k,hk,hd⟩ := unique_not_gate_sens a b g o x (fun _ : Fin n => true)
      (by simp) h h1 ha hb hg
    have hkj : k = j := Option.some.inj (hk.symm.trans hj)
    subst k
    have m := pure_wiresFrom a (input_wireLE x (fun _ : Fin n => true) (by simp))
      (by simp) ha j
    change (Circuit.mk a j).eval (List.ofFn x) = true →
      (Circuit.mk a j).eval (List.ofFn (fun _ : Fin n => true)) = true at m
    cases e : (Circuit.mk a j).eval (List.ofFn x)
    · rfl
    · exfalso
      exact hd (e.trans (m e).symm)

end PrivateAnti

namespace PrivateAnti
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {n : ℕ}

def NRO (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ Q : Finset (Fin n) → ((Fin n → Bool) → Bool) → Prop,
    (∀ i : Fin n, Q {i} (fun x => x i)) →
    (∀ A B a b, Disjoint A B → Q A a → Q B b →
      Q (A ∪ B) (fun x => a x && b x) ∧ Q (A ∪ B) (fun x => a x || b x)) →
    (∀ A a, Q A a → Q A (fun x => !(a x))) → Q S f

theorem nro_and {A B : Finset (Fin n)} {a b : (Fin n → Bool) → Bool}
    (hd : Disjoint A B) (ha : NRO A a) (hb : NRO B b) : NRO (A ∪ B) (fun x => a x && b x) :=
  fun Q hl hj hu => (hj A B a b hd (ha Q hl hj hu) (hb Q hl hj hu)).1

theorem nro_or {A B : Finset (Fin n)} {a b : (Fin n → Bool) → Bool}
    (hd : Disjoint A B) (ha : NRO A a) (hb : NRO B b) : NRO (A ∪ B) (fun x => a x || b x) :=
  fun Q hl hj hu => (hj A B a b hd (ha Q hl hj hu) (hb Q hl hj hu)).2

theorem nro_not {A : Finset (Fin n)} {a : (Fin n → Bool) → Bool}
    (ha : NRO A a) : NRO A (fun x => !(a x)) :=
  fun Q hl hj hu => hu A a (ha Q hl hj hu)

theorem nro_of_ro {A : Finset (Fin n)} {a : (Fin n → Bool) → Bool} (h : RO A a) :
    NRO A a := fun Q hl hj _ => h Q hl hj

def FamN (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool) (W : Finset ℕ) : Prop :=
  (∀ w ∈ W, NRO (L.getD w ∅) (F w)) ∧
  (∀ w ∈ W, ∀ v ∈ W, w ≠ v → Disjoint (L.getD w ∅) (L.getD v ∅))

def TightN (t : ℕ) (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card = t + W.card → FamN L F W

theorem tight_inputsN : TightN 0 (inputSupps n) (fun j x => (List.ofFn x).getD j false) := by
  intro W he
  have h := tight_inputs W he
  exact ⟨fun w hw => nro_of_ro (h.1 w hw), h.2⟩
theorem tight_stepN_bin (t : ℕ) (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool)
    (g : Gate) (ho : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hlen : g.inputs.length ≤ 2)
    (hc : Cnt t L) (ht : TightN t L F) :
    TightN (t+1) (L ++ [gateSupp L g]) (nextF L F g) := by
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
  have hnew : NRO (gateSupp L g) (nextF L F g L.length) := by
    rw [hS]
    have hd := hF.2 a haP b hbP hab
    rcases hop with hop | hop
    · have hf : nextF L F g L.length = (fun x => F a x && F b x) := by
        funext x; simp [nextF,hin,hop,GateOp.eval]
      rw [hf]; exact nro_and hd (hF.1 a haP) (hF.1 b hbP)
    · have hf : nextF L F g L.length = (fun x => F a x || F b x) := by
        funext x; simp [nextF,hin,hop,GateOp.eval]
      rw [hf]; exact nro_or hd (hF.1 a haP) (hF.1 b hbP)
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



theorem tight_stepN_not (t : ℕ) (L : List (Finset (Fin n))) (F : ℕ → (Fin n → Bool) → Bool)
    (g : Gate) (ho : g.op = .not)
    (hc : Cnt t L) (ht : TightN t L F) :
    TightN t (L ++ [gateSupp L g]) (nextF L F g) := by
  intro W heq
  by_cases hW : L.length ∈ W
  · let E := W.erase L.length
    let B := (reads g).toFinset
    let P := E ∪ B
    have hEc : E.card + 1 = W.card := Finset.card_erase_add_one hW
    have hBc : B.card ≤ 1 := le_trans (List.toFinset_card_le _) (by simp [reads,ho])
    have hPc : P.card ≤ E.card + B.card := Finset.card_union_le _ _
    rw [union_step L g W hW] at heq
    change (P.biUnion fun j => L.getD j ∅).card = t + W.card at heq
    have hcP := hc P
    have hB1 : B.card = 1 := by omega
    have hPexact : P.card = E.card + B.card := by omega
    have hTexact : (P.biUnion fun j => L.getD j ∅).card = t + P.card := by omega
    have hEB : Disjoint E B := Finset.card_union_eq_card_add_card.mp hPexact
    obtain ⟨i, r, hi⟩ : ∃ i r, g.inputs = i :: r := by
      cases hI : g.inputs with
      | nil => simp [B,reads,ho,hI] at hB1
      | cons i r => exact ⟨i,r,rfl⟩
    have hr : reads g = [i] := by simp [reads,ho,hi]
    have hiB : i ∈ B := by simp [B,hr]
    have hiP : i ∈ P := Finset.mem_union_right _ hiB
    have hF := ht P hTexact
    have hEP : E ⊆ P := Finset.subset_union_left
    have hS : gateSupp L g = L.getD i ∅ := by simp [gateSupp,hr]
    have hnew : NRO (gateSupp L g) (nextF L F g L.length) := by
      rw [hS]
      have hf : nextF L F g L.length = (fun x => !(F i x)) := by
        funext x; simp [nextF,ho,hi,GateOp.eval]
      rw [hf]; exact nro_not (hF.1 i hiP)
    have hother : ∀ w ∈ E, (L ++ [gateSupp L g]).getD w ∅ = L.getD w ∅ :=
      fun w hw => getD_snoc_ne _ _ _ _ (Finset.ne_of_mem_erase hw)
    have hnewdis : ∀ w ∈ E, Disjoint (gateSupp L g) (L.getD w ∅) := by
      intro w hw
      rw [hS]
      exact hF.2 i hiP w (hEP hw) (by intro h; subst w; exact Finset.disjoint_left.1 hEB hw hiB)
    constructor
    · intro w hw
      by_cases hwk : w = L.length
      · subst w; rw [getD_snoc_eq]; exact hnew
      · have hwE : w ∈ E := Finset.mem_erase.mpr ⟨hwk,hw⟩
        rw [hother w hwE]
        have hf : nextF L F g w = F w := by funext x; simp [nextF,hwk]
        rw [hf]; exact hF.1 w (hEP hwE)
    · intro w hw v hv hne
      by_cases hwk : w = L.length
      · subst w
        have hvE : v ∈ E := Finset.mem_erase.mpr ⟨hne.symm,hv⟩
        rw [getD_snoc_eq,hother v hvE]
        exact hnewdis v hvE
      · have hwE : w ∈ E := Finset.mem_erase.mpr ⟨hwk,hw⟩
        rw [hother w hwE]
        by_cases hvk : v = L.length
        · subst v; rw [getD_snoc_eq]; exact (hnewdis w hwE).symm
        · have hvE : v ∈ E := Finset.mem_erase.mpr ⟨hvk,hv⟩
          rw [hother v hvE]; exact hF.2 w (hEP hwE) v (hEP hvE) hne
  · have hother : ∀ j ∈ W, (L ++ [gateSupp L g]).getD j ∅ = L.getD j ∅ :=
      fun j hj => getD_snoc_ne _ _ _ _ (fun h => hW (h ▸ hj))
    have hU : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅) =
        (W.biUnion fun j => L.getD j ∅) := Finset.biUnion_congr rfl hother
    rw [hU] at heq
    have hF := ht W heq
    constructor
    · intro w hw
      rw [hother w hw]
      have hf : nextF L F g w = F w := by
        funext x; simp [nextF,show w ≠ L.length from fun h => hW (h ▸ hw)]
      rw [hf]; exact hF.1 w hw
    · intro w hw v hv hne
      rw [hother w hw,hother v hv]; exact hF.2 w hw v hv hne
theorem tight_suppsFromN (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n)))
    (v : (Fin n → Bool) → List Bool), (∀ x, (v x).length = L.length) →
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
    Cnt t L → TightN t L (fun j x => (v x).getD j false) →
    TightN (t+totalCost gs) (suppsFrom gs L) (fun j x => (wiresFrom gs (v x)).getD j false) := by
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
    have ht' : TightN (t+stepCost g) (L ++ [gateSupp L g]) (fun j x => (v' x).getD j false) := by
      rw [hf]
      by_cases hn : g.op = .not
      · simpa [stepCost, hn] using tight_stepN_not t L _ g hn hc ht
      · have hs : stepCost g = 1 := by cases e : g.op <;> simp_all [stepCost]
        simpa [hs] using tight_stepN_bin t L _ g hgg.1 hgg.2 hc ht
    have hres := ih (t+stepCost g) (L ++ [gateSupp L g]) v' hv'
      (fun g' h => hg g' (List.mem_cons_of_mem g h)) (cnt_step_cost t L g hgg.2 hc) ht'
    simpa only [totalCost, Nat.add_assoc,
      suppsFrom,wiresFrom,List.foldl_cons,v'] using hres


end PrivateAnti

namespace PrivateAnti
def NoCrossSigned {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (u v : Fin n → Bool) (p q : Fin n), p ≠ q →
    f u = true → f v = false →
    f (setBit u p (v p)) = false → f (setBit u q (v q)) = false →
    f (setBit v p (u p)) = true → f (setBit v q (u q)) = true → False

theorem noCrossSignedAndLeft {n : ℕ} {A B : Finset (Fin n)} {a b : (Fin n → Bool) → Bool}
    (hd : Disjoint A B) (da : Depends A a) (db : Depends B b) (na : NoCrossSigned a)
    (u v : Fin n → Bool) (p q : Fin n) (hpq : p ≠ q)
    (ua : a u = true) (ub : b u = true) (va : a v = false)
    (up : (a (setBit u p (v p)) && b (setBit u p (v p))) = false)
    (uq : (a (setBit u q (v q)) && b (setBit u q (v q))) = false)
    (vp : a (setBit v p (u p)) = true) (vq : a (setBit v q (u q)) = true) : False := by
  have hmem : ∀ i, a (setBit v i (u i)) = true → i ∈ A := by
    intro i hi
    by_contra hn
    rw [depends_set da v i (u i) hn, va] at hi
    contradiction
  have hp := hmem p vp
  have hq := hmem q vq
  have hp' : p ∉ B := fun h => Finset.disjoint_left.1 hd hp h
  have hq' : q ∉ B := fun h => Finset.disjoint_left.1 hd hq h
  rw [depends_set db u p (v p) hp',ub] at up
  rw [depends_set db u q (v q) hq',ub] at uq
  exact na u v p q hpq ua va (by simpa using up) (by simpa using uq) vp vq

theorem noCrossSignedOrLeft {n : ℕ} {A B : Finset (Fin n)} {a b : (Fin n → Bool) → Bool}
    (hd : Disjoint A B) (da : Depends A a) (db : Depends B b) (na : NoCrossSigned a)
    (u v : Fin n → Bool) (p q : Fin n) (hpq : p ≠ q)
    (ua : a u = true) (va : a v = false) (vb : b v = false)
    (up : a (setBit u p (v p)) = false) (uq : a (setBit u q (v q)) = false)
    (vp : (a (setBit v p (u p)) || b (setBit v p (u p))) = true)
    (vq : (a (setBit v q (u q)) || b (setBit v q (u q))) = true) : False := by
  have hmem : ∀ i, a (setBit u i (v i)) = false → i ∈ A := by
    intro i hi
    by_contra hn
    rw [depends_set da u i (v i) hn,ua] at hi
    contradiction
  have hp := hmem p up
  have hq := hmem q uq
  have hp' : p ∉ B := fun h => Finset.disjoint_left.1 hd hp h
  have hq' : q ∉ B := fun h => Finset.disjoint_left.1 hd hq h
  rw [depends_set db v p (u p) hp',vb] at vp
  rw [depends_set db v q (u q) hq',vb] at vq
  exact na u v p q hpq ua va up uq (by simpa using vp) (by simpa using vq)

theorem nro_noCross {n : ℕ} {S : Finset (Fin n)} {f : (Fin n → Bool) → Bool}
    (h : NRO S f) : NoCrossSigned f := by
  apply (h (fun S f => Depends S f ∧ NoCrossSigned f) ?_ ?_ ?_).2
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
        · exact noCrossSignedAndLeft hd ha.1 hb.1 ha.2 u v p q hpq hu.1 hu.2 hv hup huq hvp.1 hvq.1
        · exact noCrossSignedAndLeft hd.symm hb.1 ha.1 hb.2 u v p q hpq hu.2 hu.1 hv
            (by rw [Bool.and_comm]; exact hup) (by rw [Bool.and_comm]; exact huq) hvp.2 hvq.2
    · refine ⟨?_,?_⟩
      · intro u v h
        obtain ⟨ea,eb⟩ := hdep u v h
        dsimp only; rw [ea,eb]
      · intro u v p q hpq hu hv hup huq hvp hvq
        simp only [Bool.or_eq_false_iff] at hv hup huq
        have hu' : a u = true ∨ b u = true := by simpa only [Bool.or_eq_true] using hu
        rcases hu' with hu | hu
        · exact noCrossSignedOrLeft hd ha.1 hb.1 ha.2 u v p q hpq hu hv.1 hv.2 hup.1 huq.1 hvp hvq
        · exact noCrossSignedOrLeft hd.symm hb.1 ha.1 hb.2 u v p q hpq hu hv.2 hv.1 hup.2 huq.2
            (by rw [Bool.or_comm]; exact hvp) (by rw [Bool.or_comm]; exact hvq)


  · intro A a ha
    constructor
    · intro x y h
      have hv := ha.1 x y h
      exact congrArg Bool.not hv
    · intro u v p q hpq hu hv hup huq hvp hvq
      exact ha.2 v u p q hpq
        (by simpa using hv) (by simpa using hu)
        (by simpa using hvp) (by simpa using hvq)
        (by simpa using hup) (by simpa using huq)

end PrivateAnti

namespace PrivateAnti
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem nro_of_tight (c : Circuit) (n : ℕ)
    (hf : ∀ g ∈ c.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (E : Finset (Fin n)) (hE : E.card = totalCost c.gates + 1)
    (hsens : ∀ i ∈ E, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧ c.eval (List.ofFn x) ≠ c.eval (List.ofFn y)) :
    NRO E (fun x => c.eval (List.ofFn x)) := by
  let L := suppsFrom c.gates (inputSupps n)
  let S := L.getD c.output ∅
  have hc := cnt_suppsFrom_cost c.gates 0 (inputSupps n) (fun g hg => (hf g hg).2) cnt_inputs
  have hs : S.card ≤ totalCost c.gates + 1 := by
    have := hc {c.output}
    simpa only [Finset.singleton_biUnion,Finset.card_singleton,zero_add] using this
  have hsub : E ⊆ S := by
    intro i hi
    by_contra hni
    obtain ⟨x,y,hxy,hne⟩ := hsens i hi
    apply hne
    have hdep := (agree_wiresFrom x y c.gates _ _ _ (agree_inputs x y)).2.2 c.output
    exact hdep (fun j hj => hxy j (fun e => by subst j; exact hni hj))
  have heq : E = S := Finset.eq_of_subset_of_card_le hsub (by rw [hE]; exact hs)
  have hT := tight_suppsFromN c.gates 0 (inputSupps n) (fun x => List.ofFn x)
    (fun x => by simp [inputSupps]) hf cnt_inputs tight_inputsN
  have hcT : (({c.output} : Finset ℕ).biUnion fun j => L.getD j ∅).card =
      (0 + totalCost c.gates) + ({c.output} : Finset ℕ).card := by
    simp only [Finset.singleton_biUnion,Finset.card_singleton,zero_add]
    change S.card = totalCost c.gates + 1
    rw [← heq]
    exact hE
  have hR := (hT {c.output} hcT).1 c.output (Finset.mem_singleton_self _)
  change NRO S (fun x => c.eval (List.ofFn x)) at hR
  rwa [heq]

/-- If a small non-read-once circuit reverses the endpoints, its complement
has a positive circuit with one fewer gate. -/
theorem small_negative_complement (c : Circuit) (n : ℕ)
    (hsize : c.gates.length ≤ n + 1) (hfan : FanInTwo c)
    (h0 : c.eval (List.ofFn (fun _ : Fin n => false)) = true)
    (h1 : c.eval (List.ofFn (fun _ : Fin n => true)) = false)
    (hno : ¬NoCrossSigned (fun x : Fin n → Bool => c.eval (List.ofFn x)))
    (hsens : ∀ i : Fin n, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧ c.eval (List.ofFn x) ≠ c.eval (List.ofFn y)) :
    ∃ d : Circuit, Monotone2 d ∧ d.size ≤ n ∧
       ∀ x : Fin n → Bool, d.eval (List.ofFn x) = !(c.eval (List.ofFn x)) := by
  have hallow : ∀ g ∈ c.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hfan g hg
  have hE : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hcost0 := ess_cost c n (fun g hg => (hallow g hg).2) Finset.univ (fun i _ => hsens i)
  rw [hE] at hcost0
  have hcost : n ≤ totalCost c.gates := by
    by_contra! h
    have hEq : (Finset.univ : Finset (Fin n)).card = totalCost c.gates + 1 := by rw [hE]; omega
    exact hno (nro_noCross (nro_of_tight c n hallow Finset.univ hEq (fun i _ => hsens i)))
  have hn := negative_requires_not c (fun _ : Fin n => false) (fun _ : Fin n => true)
    (by simp) h0 h1 (fun g hg => (hallow g hg).1)
  have hn1 : notCount c.gates = 1 := by have := costPlusNot c.gates; omega
  obtain ⟨a,g,b,hC,hg,ha,hb⟩ := uniqueNot c.gates hn1
  have hA : ∀ v ∈ a, v ∈ c.gates := fun v hv => by rw [hC]; exact List.mem_append.2 (Or.inl hv)
  have hB : ∀ v ∈ b, v ∈ c.gates :=
    fun v hv => by rw [hC]; exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hv))
  have pure (S : List Gate) (hs : ∀ g ∈ S, g ∈ c.gates) (hp : ∀ g ∈ S, g.op ≠ .not) :
      ∀ v ∈ S, v.op = .and ∨ v.op = .or := by
    intro v hv
    rcases (hallow v (hs v hv)).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hp v hv h).elim
  obtain ⟨j,hj,heq⟩ := one_negation_collapse a b g c.output (pure a hA ha) (pure b hB hb) hg
    (by simpa only [Circuit.eval,Circuit.wires,hC] using h0)
    (by simpa only [Circuit.eval,Circuit.wires,hC] using h1)
  refine ⟨⟨a,j⟩, ?_, ?_,?_⟩
  · intro v hv
    exact ⟨(pure a hA ha v hv).elim Or.inl Or.inr,(hallow v (hA v hv)).2⟩
  · change a.length ≤ n
    rw [hC, List.length_append, List.length_cons] at hsize
    omega
  · intro x
    have he : c.eval (List.ofFn x) = !((Circuit.mk a j).eval (List.ofFn x)) := by
      simpa only [Circuit.eval,Circuit.wires,hC] using heq x
    rw [he, Bool.not_not]

end PrivateAnti

namespace PrivateAnti
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem negative_signed_lower {n : ℕ} {f : (Fin n → Bool) → Bool}
    (h0 : f (fun _ => false) = true) (h1 : f (fun _ => true) = false)
    (hno : ¬NoCrossSigned f)
    (hsens : ∀ i : Fin n, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y) :
    ∀ t, HasCircuitSize n f t → n + 1 ≤ t := by
  rintro t ⟨c,hfan,hsize,he⟩
  have hallow : ∀ g ∈ c.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hfan g hg
  have he' : (fun x : Fin n → Bool => c.eval (List.ofFn x)) = f := funext he
  have hs : ∀ i : Fin n, ∃ x y : Fin n → Bool,
      (∀ j, j ≠ i → x j = y j) ∧ c.eval (List.ofFn x) ≠ c.eval (List.ofFn y) := by
    intro i
    obtain ⟨x,y,hxy,hne⟩ := hsens i
    exact ⟨x,y,hxy, by rwa [he,he]⟩
  have hE : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hcost0 := ess_cost c n (fun g hg => (hallow g hg).2) Finset.univ (fun i _ => hs i)
  rw [hE] at hcost0
  have hcost : n ≤ totalCost c.gates := by
    by_contra! h
    have hEq : (Finset.univ : Finset (Fin n)).card = totalCost c.gates + 1 := by rw [hE]; omega
    exact (he'.symm ▸ hno) (nro_noCross (nro_of_tight c n hallow Finset.univ hEq (fun i _ => hs i)))
  have hn := negative_requires_not c (fun _ : Fin n => false) (fun _ : Fin n => true)
    (by simp) (by rwa [he]) (by rwa [he]) (fun g hg => (hallow g hg).1)
  have hsum := costPlusNot c.gates
  change c.gates.length ≤ t at hsize
  omega

end PrivateAnti

/- Gate-restriction helpers adapted from s66lem, open-goat/pequalnp-proofs PR #92737,
   head 008a5d3c4b0d25e7fc7b2c11618b56b098317106, Apache-2.0. -/
namespace PrivateRestriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



end PrivateRestriction


namespace PrivateRestrictionProof
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PrivateAnti PrivateRestriction
def bitsAt {n : ℕ} (r : ℕ) (i : Fin n) : Bool := r.testBit i.val

def tab0 (x : Fin 7 → Bool) : Bool := (71112212765971203489791 : ℕ).testBit (tableIndex x)
def tab1 (x : Fin 6 → Bool) : Bool := (219131412479 : ℕ).testBit (tableIndex x)
def tab2 (x : Fin 5 → Bool) : Bool := (329727 : ℕ).testBit (tableIndex x)
def tab3 (x : Fin 4 → Bool) : Bool := (319 : ℕ).testBit (tableIndex x)
def flip3 : Fin 4 → ℕ := ![8,4,2,1]
theorem transitions3 : ∀ i : Fin 4, tab3 (bitsAt (flip3 i)) = true ∧
    tab3 (setBit (bitsAt (flip3 i)) i true) = false := by decide +kernel
theorem lb3 : ∀ s, HasCircuitSize 4 tab3 s → 5 ≤ s := by
  apply negative_signed_lower (by decide +kernel) (by decide +kernel)
  · intro H
    exact H (bitsAt 8) (bitsAt 6) 1 2 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro i; refine ⟨bitsAt (flip3 i),setBit (bitsAt (flip3 i)) i true,
      fun j hj => by simp [setBit,hj],?_⟩
    rw [(transitions3 i).1,(transitions3 i).2]
    decide

theorem eq2_0 : (fun x : Fin 4 → Bool => tab2 (insertBit ⟨1, by decide⟩ false x)) = tab3 := by
  have h : ∀ x : Fin 4 → Bool, tab2 (insertBit ⟨1, by decide⟩ false x) = tab3 x := by
    decide +kernel
  exact funext h
def tab4 (x : Fin 4 → Bool) : Bool := (287 : ℕ).testBit (tableIndex x)
def flip4 : Fin 4 → ℕ := ![4,4,1,1]
theorem transitions4 : ∀ i : Fin 4, tab4 (bitsAt (flip4 i)) = true ∧
    tab4 (setBit (bitsAt (flip4 i)) i true) = false := by decide +kernel
theorem lb4 : ∀ s, HasCircuitSize 4 tab4 s → 5 ≤ s := by
  apply negative_signed_lower (by decide +kernel) (by decide +kernel)
  · intro H
    exact H (bitsAt 8) (bitsAt 5) 0 2 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro i; refine ⟨bitsAt (flip4 i),setBit (bitsAt (flip4 i)) i true,
      fun j hj => by simp [setBit,hj],?_⟩
    rw [(transitions4 i).1,(transitions4 i).2]
    decide

theorem eq2_1 : (fun x : Fin 4 → Bool => tab2 (insertBit ⟨1, by decide⟩ true x)) = tab4 := by
  have h : ∀ x : Fin 4 → Bool, tab2 (insertBit ⟨1, by decide⟩ true x) = tab4 x := by
    decide +kernel
  exact funext h
theorem lb2 : ∀ s, HasCircuitSize 5 tab2 s → 7 ≤ s := by
  refine size_ge_add_two_of_restrict tab2 ⟨1, by decide⟩
    ⟨bitsAt 5, by decide +kernel⟩
    ⟨bitsAt 6, bitsAt 0, by decide +kernel⟩
    ⟨bitsAt 5, bitsAt 0, by decide +kernel⟩
    5 ?_ ?_
  · rw [eq2_0]; intro s hs; have h := lb3 s hs; omega
  · rw [eq2_1]; intro s hs; have h := lb4 s hs; omega

theorem eq1_1 : (fun x : Fin 5 → Bool => tab1 (insertBit ⟨0, by decide⟩ true x)) = tab2 := by
  have h : ∀ x : Fin 5 → Bool, tab1 (insertBit ⟨0, by decide⟩ true x) = tab2 x := by
    decide +kernel
  exact funext h
theorem lb1 : ∀ s, HasCircuitSize 6 tab1 s → 8 ≤ s := by
  refine size_ge_add_one_of_restrict tab1 ⟨0, by decide⟩ true
    ⟨bitsAt 12, by decide +kernel⟩
    ⟨bitsAt 11, bitsAt 0, by decide +kernel⟩
    7 ?_
  · rw [eq1_1]; intro s hs; have h := lb2 s hs; omega

theorem eq0_0 : (fun x : Fin 6 → Bool => tab0 (insertBit ⟨0, by decide⟩ false x)) = tab1 := by
  have h : ∀ x : Fin 6 → Bool, tab0 (insertBit ⟨0, by decide⟩ false x) = tab1 x := by
    decide +kernel
  exact funext h
def tab5 (x : Fin 6 → Bool) : Bool := (219128266751 : ℕ).testBit (tableIndex x)
def tab6 (x : Fin 5 → Bool) : Bool := (340991 : ℕ).testBit (tableIndex x)
def flip6 : Fin 5 → ℕ := ![16,8,16,2,1]
theorem transitions6 : ∀ i : Fin 5, tab6 (bitsAt (flip6 i)) = true ∧
    tab6 (setBit (bitsAt (flip6 i)) i true) = false := by decide +kernel
theorem lb6 : ∀ s, HasCircuitSize 5 tab6 s → 6 ≤ s := by
  apply negative_signed_lower (by decide +kernel) (by decide +kernel)
  · intro H
    exact H (bitsAt 7) (bitsAt 24) 3 4 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro i; refine ⟨bitsAt (flip6 i),setBit (bitsAt (flip6 i)) i true,
      fun j hj => by simp [setBit,hj],?_⟩
    rw [(transitions6 i).1,(transitions6 i).2]
    decide

theorem eq5_0 : (fun x : Fin 5 → Bool => tab5 (insertBit ⟨0, by decide⟩ false x)) = tab6 := by
  have h : ∀ x : Fin 5 → Bool, tab5 (insertBit ⟨0, by decide⟩ false x) = tab6 x := by
    decide +kernel
  exact funext h
def tab7 (x : Fin 5 → Bool) : Bool := (328703 : ℕ).testBit (tableIndex x)
def flip7 : Fin 5 → ℕ := ![16,8,8,2,1]
theorem transitions7 : ∀ i : Fin 5, tab7 (bitsAt (flip7 i)) = true ∧
    tab7 (setBit (bitsAt (flip7 i)) i true) = false := by decide +kernel
theorem lb7 : ∀ s, HasCircuitSize 5 tab7 s → 6 ≤ s := by
  apply negative_signed_lower (by decide +kernel) (by decide +kernel)
  · intro H
    exact H (bitsAt 18) (bitsAt 12) 2 3 (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro i; refine ⟨bitsAt (flip7 i),setBit (bitsAt (flip7 i)) i true,
      fun j hj => by simp [setBit,hj],?_⟩
    rw [(transitions7 i).1,(transitions7 i).2]
    decide

theorem eq5_1 : (fun x : Fin 5 → Bool => tab5 (insertBit ⟨0, by decide⟩ true x)) = tab7 := by
  have h : ∀ x : Fin 5 → Bool, tab5 (insertBit ⟨0, by decide⟩ true x) = tab7 x := by
    decide +kernel
  exact funext h
theorem lb5 : ∀ s, HasCircuitSize 6 tab5 s → 8 ≤ s := by
  refine size_ge_add_two_of_restrict tab5 ⟨0, by decide⟩
    ⟨bitsAt 12, by decide +kernel⟩
    ⟨bitsAt 10, bitsAt 0, by decide +kernel⟩
    ⟨bitsAt 10, bitsAt 0, by decide +kernel⟩
    6 ?_ ?_
  · rw [eq5_0]; intro s hs; have h := lb6 s hs; omega
  · rw [eq5_1]; intro s hs; have h := lb7 s hs; omega

theorem eq0_1 : (fun x : Fin 6 → Bool => tab0 (insertBit ⟨0, by decide⟩ true x)) = tab5 := by
  have h : ∀ x : Fin 6 → Bool, tab0 (insertBit ⟨0, by decide⟩ true x) = tab5 x := by
    decide +kernel
  exact funext h
theorem lb0 : ∀ s, HasCircuitSize 7 tab0 s → 10 ≤ s := by
  refine size_ge_add_two_of_restrict tab0 ⟨0, by decide⟩
    ⟨bitsAt 20, by decide +kernel⟩
    ⟨bitsAt 22, bitsAt 0, by decide +kernel⟩
    ⟨bitsAt 20, bitsAt 0, by decide +kernel⟩
    8 ?_ ?_
  · rw [eq0_0]; intro s hs; have h := lb1 s hs; omega
  · rw [eq0_1]; intro s hs; have h := lb5 s hs; omega

def withNot (n : ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates ++ [⟨.not, [C.output]⟩], n + C.gates.length⟩

theorem withNot_ok {n : ℕ} (C : Circuit) (h : FanInTwo C) :
    FanInTwo (withNot n C) := by
  intro g hg
  simp only [withNot, List.mem_append, List.mem_singleton] at hg
  rcases hg with hm | rfl
  · exact h g hm
  · simp

theorem withNot_eval {n : ℕ} (C : Circuit) (x : Fin n → Bool) :
    (withNot n C).eval (List.ofFn x) = !(C.eval (List.ofFn x)) := by
  have hh : (C.wires (List.ofFn x)).length = n + C.gates.length := by
    simpa [Circuit.wires] using (PrivateRestriction.wires_length C.gates (List.ofFn x))
  have hw : (withNot n C).wires (List.ofFn x) =
      C.wires (List.ofFn x) ++ [!(C.eval (List.ofFn x))] := by
    simp [withNot, Circuit.wires, Circuit.eval, List.foldl_append, GateOp.eval]
  unfold Circuit.eval at *
  rw [hw]
  change ((C.wires (List.ofFn x)) ++ [!(C.wires (List.ofFn x)).getD C.output false]).getD
    (n + C.gates.length) false = _
  rw [PrivateRestriction.list_getD_append_right, hh]
  simp

def actual (x : Fin 7 → Bool) : Bool := (340282366920938392351161841460564721664 : ℕ).testBit (tableIndex x)

theorem actual_lower (s : ℕ) (h : HasCircuitSize 7 actual s) : 9 ≤ s := by
  rcases h with ⟨C, hf, hs, he⟩
  have hnot : HasCircuitSize 7 tab0 (s+1) := by
    refine ⟨withNot 7 C, withNot_ok C hf, ?_, ?_⟩
    · simp only [withNot, Circuit.size, List.length_append, List.length_singleton]
      simpa [Circuit.size] using Nat.add_le_add_right hs 1
    · have hb : ∀ x : Fin 7 → Bool, (!(actual x)) = tab0 x := by decide +kernel
      intro x
      rw [withNot_eval, he x, hb x]
  have z := lb0 (s+1) hnot
  omega

def witness : Circuit := ⟨[⟨.or, [2,4]⟩,
  ⟨.or, [0,7]⟩,
  ⟨.and, [3,8]⟩,
  ⟨.and, [1,4]⟩,
  ⟨.or, [9,10]⟩,
  ⟨.or, [6,11]⟩,
  ⟨.and, [5,12]⟩,
  ⟨.and, [6,7]⟩,
  ⟨.or, [13,14]⟩],15⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 actual 9 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo,witness]
  · decide +kernel

end PrivateRestrictionProof


end PEqualNP.Outside.V_meta_103496__k9

theorem PEqualNP.Outside.V_meta_103496__k9 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351161841460564721664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351161841460564721664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 9 ≤ s :=
  ⟨PEqualNP.Outside.V_meta_103496__k9.PrivateRestrictionProof.upper, PEqualNP.Outside.V_meta_103496__k9.PrivateRestrictionProof.actual_lower⟩

