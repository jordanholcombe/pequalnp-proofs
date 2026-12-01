import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_93936__k8
namespace Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem w_tableIndex_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

theorem w_tableIndex_lt : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
    intro x
    rw [w_tableIndex_succ, pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

theorem w_testBit_tableIndex : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i
    have hlt := w_tableIndex_lt (fun i : Fin n => x i.castSucc)
    rw [w_tableIndex_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
      rw [hj]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero]
        exact ih _ j

/-- The input whose table position is `j`: bit `i` of `j` on input wire `i`. -/
private def w_bitsOf (n j : ℕ) : Fin n → Bool := fun i => Nat.testBit j i

private theorem w_bitsOf_tableIndex {n : ℕ} (x : Fin n → Bool) : w_bitsOf n (tableIndex x) = x := by
  funext i
  exact w_testBit_tableIndex x i


def C : Circuit :=
  { gates := [
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.not, [13]⟩
    ], output := 14 }

theorem upper : HasCircuitSize 7 (fun x => (22685537872760665486308299630996034399 : Nat).testBit (tableIndex x)) 8 := by
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    have h : ∀ r : Fin 128, C.eval (List.ofFn (w_bitsOf 7 r.val)) =
        (22685537872760665486308299630996034399 : Nat).testBit (tableIndex (w_bitsOf 7 r.val)) := by decide +kernel
    have z := h ⟨tableIndex x,w_tableIndex_lt x⟩
    rwa [w_bitsOf_tableIndex] at z

end Upper

namespace Logic
open PEqualNP.Library.LRAT.LinkN PEqualNP.MetaComplexity

def target (r : Nat) : Bool := (22685537872760665486308299630996034399 : Nat).testBit r
def rows : List Nat := [17,21,65,80,81,86,102,103,108,110,118]
def pickA (i : Fin 7) : Nat := ([80,108,17,102,65,86,17] : List Nat).getD i.val 0
def pickB (i : Fin 7) : Nat := ([81,110,21,110,81,118,81] : List Nat).getD i.val 0

theorem pair_data : ∀ i : Fin 7, pickA i ∈ rows ∧ pickB i ∈ rows ∧
    target (pickA i) = true ∧ target (pickB i) = false ∧
    (∀ q : Fin 7, q ≠ i → (pickA i).testBit q.val = (pickB i).testBit q.val) := by decide +kernel

def ports (M : Model) (j : Nat) : List Nat :=
  if M.pad 7 j then [] else if M.op j = 3 then [M.s1 j] else [M.s1 j, M.s2 j]

def usedWires (M : Model) : List Nat := M.so :: (List.range 7).flatMap (ports M)

theorem input_used (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (i : Fin 7) :
    i.val ∈ usedWires M := by
  have hd := pair_data i
  by_contra h
  have hout : M.so ≠ i.val := by
    intro h'
    exact h (by simp [usedWires, h'])
  have hs : ∀ j < 7, ¬M.pad 7 j → M.s1 j ≠ i.val ∧ M.s2 j ≠ i.val := by
    intro j hj hp
    have hport : i.val ∉ ports M j := by
      intro hx
      exact h (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hx⟩))
    by_cases hn : M.op j = 3
    · have h1 : M.s1 j ≠ i.val := by
        intro he
        apply hport
        simp [ports, hp, hn, he]
      exact ⟨h1, by rw [← hv.not_eq j hj hn]; exact h1⟩
    · have h' : i.val ≠ M.s1 j ∧ i.val ≠ M.s2 j := by
        simpa [ports, hp, hn] using hport
      exact ⟨Ne.symm h'.1, Ne.symm h'.2⟩
  have getGate : ∀ j < 7, M.w j (pickA i) = M.w j (pickB i) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      rw [hv.w_eq j hj _ hd.1, hv.w_eq j hj _ hd.2.1]
      by_cases hp : M.pad 7 j
      · have hOp := hp.1
        simp [gfun, hOp]
      · have src : ∀ k, k ≠ i.val → M.sv 7 j k (pickA i) = M.sv 7 j k (pickB i) := by
          intro k hk
          unfold Model.sv
          split
          next hk7 =>
            apply hd.2.2.2.2 ⟨k,hk7⟩
            intro h'
            exact hk (congrArg Fin.val h')
          split
          next hkj => exact ih (k - 7) (by omega) (by omega)
          next => rfl
        rw [src _ (hs j hj hp).1, src _ (hs j hj hp).2]
  have he : M.sv 7 7 M.so (pickA i) = M.sv 7 7 M.so (pickB i) := by
    unfold Model.sv
    split
    next hl =>
      apply hd.2.2.2.2 ⟨M.so,hl⟩
      intro h'
      exact hout (congrArg Fin.val h')
    split
    next hlt => exact getGate (M.so - 7) (by omega)
    next => rfl
  rw [hv.out_eq _ hd.1, hv.out_eq _ hd.2.1, hd.2.2.1, hd.2.2.2.1] at he
  cases he

def nondec (a b : Bool) : Prop := a = true → b = true

theorem some_not (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) :
    ∃ j < 7, M.op j = 3 := by
  by_contra h
  have hn (j : Nat) (hj : j < 7) : M.op j ≠ 3 := fun p => h ⟨j,hj,p⟩
  have ba : ∀ i : Fin 7, nondec ((80 : Nat).testBit i.val) ((81 : Nat).testBit i.val) := by
    unfold nondec; decide +kernel
  have ha : 80 ∈ rows := by decide
  have hb : 81 ∈ rows := by decide
  have hg : ∀ j < 7, nondec (M.w j 80) (M.w j 81) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      have src : ∀ k, nondec (M.sv 7 j k 80) (M.sv 7 j k 81) := by
        intro k
        unfold Model.sv
        split
        next hk => exact ba ⟨k,hk⟩
        split
        next hk => exact ih (k-7) (by omega) (by omega)
        next => simp [nondec]
      rw [hv.w_eq j hj 80 ha, hv.w_eq j hj 81 hb]
      have h1 := src (M.s1 j)
      have h2 := src (M.s2 j)
      unfold gfun
      split
      · simpa only [nondec, Bool.and_eq_true] using
          (fun (hx : M.sv 7 j (M.s1 j) 80 = true ∧ M.sv 7 j (M.s2 j) 80 = true) =>
            And.intro (h1 hx.1) (h2 hx.2))
      split
      · simpa only [nondec, Bool.or_eq_true] using
          (fun (hx : M.sv 7 j (M.s1 j) 80 = true ∨ M.sv 7 j (M.s2 j) 80 = true) =>
            hx.elim (fun a => Or.inl (h1 a)) (fun b => Or.inr (h2 b)))
      simp [hn j hj, nondec]
  have hOut : nondec (M.sv 7 7 M.so 80) (M.sv 7 7 M.so 81) := by
    unfold Model.sv
    split
    next hk => exact ba ⟨M.so,hk⟩
    split
    next hk => exact hg (M.so-7) (by omega)
    next => simp [nondec]
  rw [hv.out_eq _ ha, hv.out_eq _ hb] at hOut
  exact Bool.noConfusion (hOut (by decide +kernel))


def alive (M : Model) (js : List Nat) : List Nat :=
  js.filter (fun j => !(decide (M.pad 7 j)))
def negs (M : Model) (js : List Nat) : List Nat :=
  js.filter (fun j => !(decide (M.pad 7 j)) && decide (M.op j = 3))

theorem ports_count (M : Model) (js : List Nat) :
    (js.flatMap (ports M)).length + (negs M js).length = 2 * (alive M js).length := by
  induction js with
  | nil => simp [alive,negs]
  | cons j js ih =>
    by_cases hp : M.pad 7 j
    · simpa [ports,alive,negs,hp] using ih
    · by_cases hn : M.op j = 3
      · simp [ports,alive,negs,hp,hn] at ih ⊢
        omega
      · simp [ports,alive,negs,hp,hn] at ih ⊢
        omega

theorem live_used (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M) (i : Nat) (hi : i < 7)
    (hp : ¬ M.pad 7 i) : 7+i ∈ usedWires M := by
  by_cases hx : i+1 < 7
  · obtain ⟨j,hij,hj,hd⟩ := nf.used i hx hp
    have hpj : ¬ M.pad 7 j := by
      intro hPad
      rcases hd with h | h
      · have := hPad.2.1; omega
      · have := hPad.2.2; omega
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩)
    by_cases hn : M.op j = 3
    · have hEq := hv.not_eq j hj hn
      simpa [ports,hpj,hn,← hEq,eq_comm] using hd
    · simpa [ports,hpj,hn,eq_comm] using hd
  · have hi6 : i = 6 := by omega
    subst i
    rcases nf.out (by decide) with hz | hp'
    · simp [usedWires,hz]
    · exact False.elim (hp hp')

private theorem list_nodup_of_card_eq (L : List Nat) (h : L.toFinset.card = L.length) :
    L.Nodup := by
  change (L : Multiset Nat).Nodup
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp h

theorem resource (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M) :
    (∀ j < 7, ¬ M.pad 7 j) ∧ (negs M (List.range 7)).length = 1 ∧ (usedWires M).Nodup := by
  let W := (usedWires M).toFinset
  let A := alive M (List.range 7)
  let B := negs M (List.range 7)
  let I : Finset Nat := Finset.range 7
  let J := A.toFinset.image (7 + ·)
  have hAnd : A.Sublist (List.range 7) := List.filter_sublist
  have hBnd : A.length ≤ 7 := by simpa using hAnd.length_le
  have hNA : A.Nodup := hAnd.nodup List.nodup_range
  have hNB : B.Nodup := List.filter_sublist.nodup List.nodup_range
  have hpos : 1 ≤ B.length := by
    obtain ⟨v,hv,hh⟩ := some_not M hv
    have hpad : ¬ M.pad 7 v := by intro h; have := h.1; omega
    have hm : v ∈ B := by simp [B,negs,hv,hh,hpad]
    rw [← List.toFinset_card_of_nodup hNB]
    exact Finset.one_le_card.mpr ⟨v,by simpa using hm⟩
  have hin : I ⊆ W := by
    intro i hi
    exact List.mem_toFinset.mpr (input_used M hv ⟨i,Finset.mem_range.mp hi⟩)
  have hjn : J ⊆ W := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j,hj,rfl⟩
    have hjm : j ∈ A := List.mem_toFinset.mp hj
    have x : j < 7 ∧ ¬M.pad 7 j := by simpa [A,alive] using hjm
    exact List.mem_toFinset.mpr (live_used M hv nf j x.1 x.2)
  have hd : Disjoint I J := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw hz
    have hs := Finset.mem_range.mp hw
    rcases Finset.mem_image.mp hz with ⟨j,_,h⟩
    omega
  have hW : W.card ≤ (usedWires M).length := List.toFinset_card_le _
  have hJ : J.card = A.length := by
    change (A.toFinset.image (7 + ·)).card = A.length
    rw [Finset.card_image_of_injective _ (by intro x y eh; change 7 + x = 7 + y at eh; omega), List.toFinset_card_of_nodup hNA]
  have hWlow : 7+A.length ≤ W.card := by
    have hW' := Finset.card_le_card (Finset.union_subset hin hjn)
    rw [Finset.card_union_of_disjoint hd, hJ] at hW'
    simpa [I] using hW'
  have hl := ports_count M (List.range 7)
  have hEq : (usedWires M).length + B.length = 1 + 2*A.length := by
    change ((List.range 7).flatMap (ports M)).length + 1 + B.length = 1 + 2*A.length
    change ((List.range 7).flatMap (ports M)).length + B.length = 2 * A.length at hl
    omega
  have hA7 : A.length = 7 := by omega
  have hB1 : B.length = 1 := by omega
  have hNd : (usedWires M).Nodup := list_nodup_of_card_eq _ (by change W.card = (usedWires M).length; omega)
  refine ⟨?_,hB1,hNd⟩
  intro j hj
  have hAt : A.toFinset = Finset.range 7 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      have hkm := List.mem_toFinset.mp hk
      have p : k < 7 ∧ ¬M.pad 7 k := by simpa [A,alive] using hkm
      exact Finset.mem_range.mpr p.1
    · simp [List.toFinset_card_of_nodup hNA,hA7]
  have hjm : j ∈ A := List.mem_toFinset.mp (by rw [hAt]; exact Finset.mem_range.mpr hj)
  have p : j < 7 ∧ ¬ M.pad 7 j := by simpa [A,alive] using hjm
  exact p.2


open PEqualNP.CircuitLowerBounds

-- Support counting follows the project support lemmas, written locally for this proof.
section Support
variable {n : Nat}
theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

/-- The support of a gate: the union of the supports of the wires it reads. -/
def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

/-- Any set `W` of wires has a joint support of size at most `t + |W|`. -/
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
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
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
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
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

end Support

def dummy (M : Model) (j : Nat) : Gate := ⟨.or,[M.s1 j, M.s2 j]⟩

def pre (M : Model) : Nat → List (Finset (Fin 7))
  | 0 => inputSupps 7
  | j+1 => pre M j ++ [gateSupp (pre M j) (dummy M j)]

theorem pre_len (M : Model) (j : Nat) : (pre M j).length = 7+j := by
  induction j with
  | zero => simp [pre,inputSupps]
  | succ k ih => simp [pre,ih]; omega

theorem pre_cnt (M : Model) (j : Nat) : Cnt j (pre M j) := by
  induction j with
  | zero => exact cnt_inputs
  | succ k ih => exact cnt_step k _ _ (by simp [dummy]) ih

theorem pre_small (M : Model) (j k : Nat) : ((pre M j).getD k ∅).card ≤ j+1 := by
  simpa using pre_cnt M j {k}

theorem pre_agree (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (a b : Nat)
    (ha : a ∈ rows) (hb : b ∈ rows) :
    ∀ j ≤ 7, ∀ k, (∀ i ∈ (pre M j).getD k ∅, a.testBit i.val = b.testBit i.val) →
      M.sv 7 j k a = M.sv 7 j k b := by
  intro j
  induction j with
  | zero =>
    intro _ k hd
    by_cases hk : k < 7
    · simp only [Model.sv, ite_eq_left hk]
      apply hd ⟨k,hk⟩
      interval_cases k <;> simp [pre,inputSupps]
    · simp [Model.sv,hk]
  | succ j ih =>
    intro hj k hd
    have hj7 : j < 7 := by omega
    by_cases hK : k = 7+j
    · subst k
      have step (r : Nat) : M.sv 7 (j+1) (7+j) r = M.w j r := by
        simp [Model.sv,show ¬ 7+j < 7 by omega,show 7+j < 7+(j+1) by omega]
      rw [step,step,hv.w_eq j hj7 a ha,hv.w_eq j hj7 b hb]
      have hs (s : Nat) (hs : s ∈ (dummy M j).inputs) : M.sv 7 j s a = M.sv 7 j s b := by
        apply ih (by omega) s
        intro i hi
        apply hd i
        change i ∈ (pre M j ++ [gateSupp (pre M j) (dummy M j)]).getD (7+j) ∅
        rw [← pre_len M j, getD_snoc_eq]
        exact (mem_gateSupp _ _ _).mpr ⟨s,hs,hi⟩
      rw [hs _ (by simp [dummy]),hs _ (by simp [dummy])]
    · have q (r : Nat) : M.sv 7 (j+1) k r = M.sv 7 j k r := by
        unfold Model.sv
        by_cases h1 : k < 7
        · simp [h1]
        · by_cases h2 : k < 7+j
          · simp [h1,h2,show k < 7+(j+1) by omega]
          · simp [h1,h2,show ¬k < 7+(j+1) by omega]
      rw [q,q]
      apply ih (by omega) k
      intro i hi
      apply hd i
      change i ∈ (pre M j ++ [gateSupp (pre M j) (dummy M j)]).getD k ∅
      rw [getD_snoc_ne _ _ _ _ (by rwa [pre_len])]
      exact hi

theorem pair_mon (i q : Fin 7) :
    nondec ((pickA i).testBit q.val) ((pickB i).testBit q.val) := by
  have test : ∀ x y : Fin 7,
      (pickA x).testBit y.val = true → (pickB x).testBit y.val = true := by decide +kernel
  exact test i q

theorem nondec_gate (o : Nat) (ho : o ≠ 3) (a b c d : Bool)
    (h1 : nondec a b) (h2 : nondec c d) : nondec (gfun o a c) (gfun o b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    by_cases ho0 : o = 0 <;> by_cases ho1 : o = 1 <;> simp_all [nondec,gfun]

theorem last_not (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M) :
    M.op 6 = 3 := by
  have res := resource M hv nf
  obtain ⟨j,hj,hn⟩ := some_not M hv
  have hUni (l : Nat) (hl : l < 7) (hnl : M.op l = 3) : j = l := by
    have h1 : j ∈ negs M (List.range 7) := by simp [negs,hj,hn,res.1 j hj]
    have h2 : l ∈ negs M (List.range 7) := by simp [negs,hl,hnl,res.1 l hl]
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp res.2.1
    rw [ha] at h1 h2
    simpa only [List.mem_singleton] using ((List.mem_singleton.mp h1).trans (List.mem_singleton.mp h2).symm)
  by_cases h6 : j = 6
  · simpa [h6] using hn
  exfalso
  have cs := pre_small M j (M.s1 j)
  let S := (pre M j).getD (M.s1 j) ∅
  have hS : S.card < Fintype.card (Fin 7) := by
    change S.card ≤ j+1 at cs
    simp only [Fintype.card_fin]
    omega
  have hmissing : ∃ i : Fin 7, i ∉ S := by
    by_contra! h
    have hu : S = Finset.univ := Finset.eq_univ_of_forall h
    simp [hu] at hS
  obtain ⟨i,hi⟩ := hmissing
  obtain ⟨ha,hb,hat,hbt,hagree⟩ := pair_data i
  have eqnot : M.sv 7 j (M.s1 j) (pickA i) = M.sv 7 j (M.s1 j) (pickB i) := by
    apply pre_agree M hv _ _ ha hb j (by omega) (M.s1 j)
    intro q hq
    apply hagree q
    intro he
    subst q
    exact hi hq
  have hw : ∀ l < 7, nondec (M.w l (pickA i)) (M.w l (pickB i)) := by
    intro l
    induction l using Nat.strongRecOn with
    | ind l ih =>
      intro hl
      rw [hv.w_eq l hl _ ha,hv.w_eq l hl _ hb]
      by_cases hjl : l = j
      · subst l
        simp [gfun,hn,eqnot,nondec]
      have hnl : M.op l ≠ 3 := fun he => hjl (hUni l hl he).symm
      have hs : ∀ k, nondec (M.sv 7 l k (pickA i)) (M.sv 7 l k (pickB i)) := by
        intro k
        unfold Model.sv
        split
        next hk => exact pair_mon i ⟨k,hk⟩
        split
        next hk => exact ih (k-7) (by omega) (by omega)
        next => simp [nondec]
      exact nondec_gate _ hnl _ _ _ _ (hs _) (hs _)
  have eqOut : nondec (M.sv 7 7 M.so (pickA i)) (M.sv 7 7 M.so (pickB i)) := by
    unfold Model.sv
    split
    next hk => exact pair_mon i ⟨M.so,hk⟩
    split
    next hk => exact hw _ (by omega)
    next => simp [nondec]
  rw [hv.out_eq _ ha,hv.out_eq _ hb,hat,hbt] at eqOut
  exact Bool.noConfusion (eqOut rfl)


theorem pre_agreeG (M : Model) {g : Nat → Bool} {R : Nat → Prop}
    (hv : Valid 7 7 g R M) (a b : Nat) (ha : R a) (hb : R b) :
    ∀ j ≤ 7, ∀ k, (∀ i ∈ (pre M j).getD k ∅, a.testBit i.val = b.testBit i.val) →
      M.sv 7 j k a = M.sv 7 j k b := by
  intro j
  induction j with
  | zero =>
    intro _ k hd
    by_cases hk : k < 7
    · simp only [Model.sv, ite_eq_left hk]
      apply hd ⟨k,hk⟩
      interval_cases k <;> simp [pre,inputSupps]
    · simp [Model.sv,hk]
  | succ j ih =>
    intro hj k hd
    have hj7 : j < 7 := by omega
    by_cases hK : k = 7+j
    · subst k
      have step (r : Nat) : M.sv 7 (j+1) (7+j) r = M.w j r := by
        simp [Model.sv,show ¬ 7+j < 7 by omega,show 7+j < 7+(j+1) by omega]
      rw [step,step,hv.w_eq j hj7 a ha,hv.w_eq j hj7 b hb]
      have hs (s : Nat) (hs : s ∈ (dummy M j).inputs) : M.sv 7 j s a = M.sv 7 j s b := by
        apply ih (by omega) s
        intro i hi
        apply hd i
        change i ∈ (pre M j ++ [gateSupp (pre M j) (dummy M j)]).getD (7+j) ∅
        rw [← pre_len M j, getD_snoc_eq]
        exact (mem_gateSupp _ _ _).mpr ⟨s,hs,hi⟩
      rw [hs _ (by simp [dummy]),hs _ (by simp [dummy])]
    · have q (r : Nat) : M.sv 7 (j+1) k r = M.sv 7 j k r := by
        unfold Model.sv
        by_cases h1 : k < 7
        · simp [h1]
        · by_cases h2 : k < 7+j
          · simp [h1,h2,show k < 7+(j+1) by omega]
          · simp [h1,h2,show ¬k < 7+(j+1) by omega]
      rw [q,q]
      apply ih (by omega) k
      intro i hi
      apply hd i
      change i ∈ (pre M j ++ [gateSupp (pre M j) (dummy M j)]).getD k ∅
      rw [getD_snoc_ne _ _ _ _ (by rwa [pre_len])]
      exact hi


def atPort (M : Model) (a j : Nat) : Nat := if a=1 then M.s1 j else M.s2 j

theorem slot_mem (M : Model) (hv : Valid 7 7 target (· ∈ rows) M)
    {j a : Nat} (hj : j<7) (hp : ¬M.pad 7 j) :
      atPort M a j ∈ ports M j := by
  by_cases h : M.op j = 3
  · have eq := hv.not_eq j hj h
    simp [atPort,ports,hp,h,← eq]
  · by_cases a1 : a=1 <;> simp [atPort,ports,hp,h,a1]

theorem port_ne (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (hn : NF 7 7 M)
    {i j a b : Nat} (hi : i<7) (hj : j<7) (hij : i<j) :
    atPort M a i ≠ atPort M b j := by
  have cr := resource M hv hn
  have nd := (List.nodup_cons.mp cr.2.2).2
  have pw := (List.nodup_flatMap.mp nd).2
  have hD := List.pairwise_iff_getElem.mp pw i j (by simpa) (by simpa) hij
  simp only [List.getElem_range, Function.onFun] at hD
  intro he
  apply List.disjoint_left.mp hD (slot_mem M hv hi (cr.1 i hi))
  rw [he]
  exact slot_mem M hv hj (cr.1 j hj)


theorem last_input (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M) :
    M.s1 6 = 12 := by
  obtain ⟨i,hi,hi7,h⟩ := nf.used 5 (by decide) ((resource M hv nf).1 5 (by decide))
  have hi6 : i=6 := by omega
  subst i
  have eq := hv.not_eq 6 (by decide) (last_not M hv nf)
  simpa [← eq] using h

theorem early_binary (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M)
    {j : Nat} (hj : j<6) : M.op j=0 ∨ M.op j=1 := by
  have res := resource M hv nf
  have hnot : M.op j ≠ 3 := by
    intro hh
    have h1 : j∈negs M (List.range 7) := by simp [negs,show j<7 by omega,hh,res.1 j (by omega)]
    have h2 : 6∈negs M (List.range 7) := by simp [negs,last_not M hv nf,res.1 6 (by decide)]
    obtain ⟨x,h⟩ := List.length_eq_one_iff.mp res.2.1
    rw [h] at h1 h2
    have he := (List.mem_singleton.mp h1).trans (List.mem_singleton.mp h2).symm
    omega
  have htwo : M.op j ≠ 2 := fun e => res.1 j (by omega) (nf.padOp j (by omega) e)
  have bound := hv.op_lt j (by omega)
  omega

theorem source_lt (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M)
    {j : Nat} (hj : j<7) :
    M.s1 j < 7+j ∧ M.s2 j < 7+j := by
  have hp := nf.noF j hj ((resource M hv nf).1 j hj)
  exact ⟨lt_of_le_of_ne (hv.s1_le j hj) hp.1,lt_of_le_of_ne (hv.s2_le j hj) hp.2⟩

def liveW (M : Model) (n w : Nat) : Prop :=
  w < 7+n ∧ w ∉ (List.range n).flatMap (ports M)

theorem srcLive (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M)
    {j : Nat} (hj : j<7) (a : Nat) : liveW M j (atPort M a j) := by
  constructor
  · by_cases ha : a=1 <;> simp [atPort,ha,source_lt M hv nf hj]
  · intro hm
    rcases List.mem_flatMap.mp hm with ⟨i,hi,hm⟩
    have hij := List.mem_range.mp hi
    have hp := (resource M hv nf).1 i (by omega)
    have src : atPort M a j = M.s1 i ∨ atPort M a j = M.s2 i := by
      by_cases hn : M.op i=3
      · exact Or.inl (by simpa [ports,hp,hn] using hm)
      · simpa [ports,hp,hn] using hm
    rcases src with he | he
    · exact (port_ne M hv nf (by omega) hj hij (a:=1) (b:=a))
        (by simpa [atPort] using he.symm)
    · exact (port_ne M hv nf (by omega) hj hij (a:=2) (b:=a))
        (by simpa [atPort] using he.symm)

theorem live_from_succ (M : Model) {j w : Nat} (hw : liveW M (j+1) w) (hn : w ≠ 7+j) :
    liveW M j w := by
  refine ⟨by have := hw.1; omega,?_⟩
  intro h
  apply hw.2
  rw [List.range_succ,List.flatMap_append,List.mem_append]
  exact Or.inl h

theorem live_not_slot (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M)
    {j w : Nat} (hj : j<7) (hw : liveW M (j+1) w) (a : Nat) :
    atPort M a j ≠ w := by
  intro he
  apply hw.2
  refine List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
  rw [← he]; exact slot_mem M hv hj ((resource M hv nf).1 j hj)

theorem pre_old (M : Model) (j w : Nat) (hn : w≠7+j) :
    (pre M (j+1)).getD w ∅ = (pre M j).getD w ∅ := by
  change (pre M j ++ [gateSupp (pre M j) (dummy M j)]).getD w ∅ = _
  rw [getD_snoc_ne _ _ _ _ (by rwa [pre_len])]

theorem pre_new (M : Model) (j : Nat) :
    (pre M (j+1)).getD (7+j) ∅ =
      (pre M j).getD (M.s1 j) ∅ ∪ (pre M j).getD (M.s2 j) ∅ := by
  change (pre M j ++ [gateSupp (pre M j) (dummy M j)]).getD (7+j) ∅ = _
  rw [← pre_len M j, getD_snoc_eq]
  simp [gateSupp,dummy]

theorem pre_disj (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M) :
    ∀ j ≤ 6, ∀ u v, liveW M j u → liveW M j v → u≠v →
    Disjoint ((pre M j).getD u ∅) ((pre M j).getD v ∅) := by
  intro j
  induction j with
  | zero =>
    intro _ u v hu hv' h
    have h1 : u<7 := hu.1
    have h2 : v<7 := hv'.1
    interval_cases u <;> interval_cases v <;> simp_all [pre,inputSupps]
  | succ j ih =>
    intro hj u v hu hv' h
    have hj' : j<7 := by omega
    have sl := srcLive M hv nf hj' 1
    have sr := srcLive M hv nf hj' 2
    simp [atPort] at sl
    simp [atPort] at sr
    by_cases hl : u=7+j
    · subst u
      have hk : v≠7+j := Ne.symm h
      have vo := live_from_succ M hv' hk
      rw [pre_new,pre_old M j v hk,Finset.disjoint_union_left]
      exact ⟨ih (by omega) _ _ sl vo (live_not_slot M hv nf hj' hv' 1),
        ih (by omega) _ _ sr vo (live_not_slot M hv nf hj' hv' 2)⟩
    · by_cases hr : v=7+j
      · subst v
        have uo := live_from_succ M hu hl
        rw [pre_old M j u hl,pre_new,Finset.disjoint_union_right]
        exact ⟨ih (by omega) _ _ uo sl (Ne.symm (live_not_slot M hv nf hj' hu 1)),
          ih (by omega) _ _ uo sr (Ne.symm (live_not_slot M hv nf hj' hu 2))⟩
      · rw [pre_old M j u hl,pre_old M j v hr]
        exact ih (by omega) _ _ (live_from_succ M hu hl) (live_from_succ M hv' hr) h

theorem pre_nonempty (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M) :
    ∀ j ≤ 6, ∀ w<7+j, ((pre M j).getD w ∅).Nonempty := by
  intro j
  induction j with
  | zero =>
    intro _ w hw
    interval_cases w <;> simp [pre,inputSupps]
  | succ j ih =>
    intro hj w hw
    by_cases h : w=7+j
    · subst w
      rw [pre_new]
      obtain ⟨i,hi⟩ := ih (by omega) (M.s1 j) (source_lt M hv nf (by omega)).1
      exact ⟨i,Finset.mem_union_left _ hi⟩
    · rw [pre_old M j w h]
      exact ih (by omega) w (by omega)



def g (x : Fin 7 → Bool) : Bool := !target (tableIndex x)
def leftCut (S : Finset (Fin 7)) (d : Bool) (x : Fin 7 → Bool) (i : Fin 7) : Bool :=
  if i ∈ S then x i else d
def rightCut (S : Finset (Fin 7)) (d : Bool) (x : Fin 7 → Bool) (i : Fin 7) : Bool :=
  if i ∈ S then d else x i

def indexSet (S : Finset (Fin 7)) : Nat :=
  tableIndex (fun i => decide (i ∈ S))

def wa (S : Finset (Fin 7)) : Fin 7 → Bool :=
  fun i => ((List.getD [0, 4, 8, 6, 1, 0, 1, 1, 2, 2, 0, 1, 1, 0, 0, 1, 34, 4, 8, 6, 1, 0, 3, 2, 2, 3, 0, 1, 6, 8, 4, 17, 18, 4, 8, 6, 1, 0, 1, 1, 2, 3, 0, 1, 1, 1, 0, 1, 2, 2, 0, 1, 1, 0, 2, 2, 2, 3, 0, 1, 6, 8, 4, 17, 17, 4, 8, 6, 1, 0, 3, 2, 2, 2, 0, 1, 1, 0, 2, 2, 1, 0, 1, 1, 1, 0, 3, 2, 1, 1, 0, 1, 6, 8, 4, 18, 17, 4, 8, 6, 1, 0, 3, 2, 2, 3, 0, 1, 6, 8, 4, 34, 1, 0, 0, 1, 1, 0, 2, 2, 1, 1, 0, 1, 6, 8, 4, 0] (indexSet S) 0) : Nat).testBit i.val
def wo (S : Finset (Fin 7)) : Fin 7 → Bool :=
  fun i => ((List.getD [0, 5, 10, 5, 5, 81, 5, 10, 10, 5, 50, 5, 5, 10, 5, 50, 50, 5, 10, 5, 5, 50, 5, 10, 10, 5, 50, 5, 5, 10, 5, 50, 50, 5, 10, 5, 5, 50, 5, 10, 10, 5, 50, 5, 5, 10, 5, 50, 50, 5, 10, 5, 5, 50, 5, 10, 10, 5, 81, 5, 5, 10, 5, 81, 81, 5, 10, 5, 5, 81, 5, 10, 10, 5, 50, 5, 5, 10, 5, 50, 50, 5, 10, 5, 5, 50, 5, 10, 10, 5, 50, 5, 5, 10, 5, 50, 50, 5, 10, 5, 5, 50, 5, 10, 10, 5, 50, 5, 5, 10, 5, 50, 50, 5, 10, 5, 5, 50, 5, 10, 10, 5, 81, 5, 5, 10, 5, 0] (indexSet S) 0) : Nat).testBit i.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem obstruction : ∀ S : Finset (Fin 7), S.Nonempty → S ≠ Finset.univ →
    g (wa S) ≠ (g (leftCut S true (wa S)) && g (rightCut S true (wa S))) ∧
    g (wo S) ≠ (g (leftCut S false (wo S)) || g (rightCut S false (wo S))) := by
  decide +kernel

theorem direct (M : Model) (hv : Valid 7 7 target (· ∈ rows) M) (nf : NF 7 7 M)
    (hfull : Valid 7 7 target (· < 128) M)
    (hIdx : ∀ x : Fin 7 → Bool, tableIndex x < 128)
    (hBits : ∀ (x : Fin 7 → Bool) (i : Fin 7), (tableIndex x).testBit i.val = x i) :
    False := by
  let S : Finset (Fin 7) := (pre M 5).getD (M.s1 5) ∅
  let T : Finset (Fin 7) := (pre M 5).getD (M.s2 5) ∅
  have ba := early_binary M hv nf (j:=5) (by decide)
  have hs := source_lt M hv nf (j:=5) (by decide)
  have hneq : M.s1 5 ≠ M.s2 5 := by
    rcases nf.ord 5 (by decide) ((resource M hv nf).1 5 (by decide)) with h | h
    · exact Nat.ne_of_lt h
    · rcases ba with e | e <;> omega
  have dis : Disjoint S T := by
    apply pre_disj M hv nf 5 (by decide) _ _ _ _ hneq
    · have h := srcLive M hv nf (j:=5) (by decide) 1
      simpa [atPort] using h
    · have h := srcLive M hv nf (j:=5) (by decide) 2
      simpa [atPort] using h
  have hs' : S.Nonempty := pre_nonempty M hv nf 5 (by decide) _ hs.1
  obtain ⟨q,hq⟩ := pre_nonempty M hv nf 5 (by decide) _ hs.2
  have hSp : S ≠ Finset.univ := by
    intro h
    exact Finset.disjoint_left.mp dis (show q∈S by rw [h]; exact Finset.mem_univ _) hq
  have hn := last_not M hv nf
  have hSrc := last_input M hv nf
  have hout : M.so=13 := by
    rcases nf.out (by decide) with a | b
    · exact a
    · exact False.elim ((resource M hv nf).1 6 (by decide) b)
  let A (x : Fin 7 → Bool) := M.sv 7 5 (M.s1 5) (tableIndex x)
  let B (x : Fin 7 → Bool) := M.sv 7 5 (M.s2 5) (tableIndex x)
  have eval (x : Fin 7 → Bool) : g x = gfun (M.op 5) (A x) (B x) := by
    have r := hfull.out_eq _ (hIdx x)
    rw [hout] at r
    change M.w 6 (tableIndex x) = _ at r
    rw [hfull.w_eq 6 (by decide) _ (hIdx x)] at r
    simp only [gfun,hn,show ¬ (3:Nat)=0 by decide,show ¬ (3:Nat)=1 by decide,
      if_false, if_true, hSrc] at r
    have sEq : M.sv 7 6 12 (tableIndex x) = M.w 5 (tableIndex x) := rfl
    rw [sEq] at r
    rw [hfull.w_eq 5 (by decide) _ (hIdx x)] at r
    simp only [g, ← r, Bool.not_not, A, B]
  have eqA (x y : Fin 7 → Bool) (h : ∀ i∈S, x i=y i) : A x = A y := by
    apply pre_agreeG M hfull _ _ (hIdx x) (hIdx y) 5 (by decide)
    intro i hi
    rw [hBits, hBits]
    exact h i hi
  have eqB (x y : Fin 7 → Bool) (h : ∀ i∈T, x i=y i) : B x = B y := by
    apply pre_agreeG M hfull _ _ (hIdx x) (hIdx y) 5 (by decide)
    intro i hi
    rw [hBits, hBits]
    exact h i hi
  have aa (x : Fin 7 → Bool) (d : Bool) : A (leftCut S d x) = A x := by
    apply eqA; intro i hi; simp [leftCut,hi]
  have ab (x : Fin 7 → Bool) (d : Bool) : A (rightCut S d x) = A (fun _ => d) := by
    apply eqA; intro i hi; simp [rightCut,hi]
  have bb (x : Fin 7 → Bool) (d : Bool) : B (rightCut S d x) = B x := by
    apply eqB
    intro i hi
    have hn' : i ∉ S := fun e => Finset.disjoint_left.mp dis e hi
    simp [rightCut,hn']
  have ba' (x : Fin 7 → Bool) (d : Bool) : B (leftCut S d x) = B (fun _ => d) := by
    apply eqB
    intro i hi
    have hn' : i ∉ S := fun e => Finset.disjoint_left.mp dis e hi
    simp [leftCut,hn']
  have obsc := obstruction S hs' hSp
  rcases ba with op | op
  · have ones : g (fun _ => true) = true := by decide +kernel
    have ab0 : A (fun _ => true)=true ∧ B (fun _ => true)=true := by
      simpa [gfun,op, Bool.and_eq_true] using (eval (fun _ => true)).symm.trans ones
    have vg (x : Fin 7 → Bool) :
        g x = (g (leftCut S true x) && g (rightCut S true x)) := by
      have e1 := eval (leftCut S true x)
      have e2 := eval (rightCut S true x)
      rw [aa,ba',ab0.2] at e1
      rw [ab,bb,ab0.1] at e2
      simp [gfun,op] at e1 e2
      rw [e1,e2]
      simpa [gfun,op] using eval x
    exact obsc.1 (vg _)
  · have zeros : g (fun _ => false) = false := by decide +kernel
    have ab0 : A (fun _ => false)=false ∧ B (fun _ => false)=false := by
      simpa [gfun,op, Bool.or_eq_false_iff] using (eval (fun _ => false)).symm.trans zeros
    have vg (x : Fin 7 → Bool) :
        g x = (g (leftCut S false x) || g (rightCut S false x)) := by
      have e1 := eval (leftCut S false x)
      have e2 := eval (rightCut S false x)
      rw [aa,ba',ab0.2] at e1
      rw [ab,bb,ab0.1] at e2
      simp [gfun,op] at e1 e2
      rw [e1,e2]
      simpa [gfun,op] using eval x
    exact obsc.2 (vg _)

end Logic


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Library.LRAT.LinkN

theorem decode_row (r : Nat) (hr : r < 128) :
    tableIndex (fun i : Fin 7 => r.testBit i.val) = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · exact Upper.w_testBit_tableIndex (fun z : Fin 7 => r.testBit z.val) ⟨i,hi⟩
  · have hh : 2^7 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hx := Upper.w_tableIndex_lt (fun z : Fin 7 => r.testBit z.val)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hh),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hr hh)]

theorem lower : ∀ t : Nat, HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685537872760665486308299630996034399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C,hG,hs,hE⟩ := h
  have hs7 : C.size ≤ 7 := by omega
  have hv := valid_ofCirc 7 7 Logic.target (· < 128) C hG hs7
    (fun r hr => by
      have p := hE (fun i : Fin 7 => r.testBit i.val)
      change C.eval (List.ofFn fun i : Fin 7 => r.testBit i.val) = Logic.target r
      simpa only [decode_row r hr, Logic.target] using p)
  obtain ⟨M,full,nf⟩ := exists_nf ⟨_, hv⟩
  have hb : ∀ r ∈ Logic.rows, r < 128 := by decide +kernel
  have valid : Valid 7 7 Logic.target (· ∈ Logic.rows) M :=
    ⟨full.op_lt,full.not_eq,full.s1_le,full.s2_le,full.so_le,
      fun j hj r hr => full.w_eq j hj r (hb r hr),
      fun r hr => full.out_eq r (hb r hr)⟩
  exact Logic.direct M valid nf full Upper.w_tableIndex_lt Upper.w_testBit_tableIndex

end PEqualNP.Outside.V_meta_93936__k8

theorem PEqualNP.Outside.V_meta_93936__k8 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685537872760665486308299630996034399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685537872760665486308299630996034399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_93936__k8.Upper.upper, PEqualNP.Outside.V_meta_93936__k8.lower⟩
