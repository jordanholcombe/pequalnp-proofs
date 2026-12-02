import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

/- Reuses the circuit restriction and input relabelling lemmas from the pequalnp-proofs project. Those helpers are namespaced here. The circuit, finite case checks, and assembly are for this target. -/

namespace PEqualNP.Outside.V_meta_129164__k11_aux

namespace RestrictionHelpers
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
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
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end RestrictionHelpers

namespace RestrictionHelpers
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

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

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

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
      congr 1
      apply List.map_congr_left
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

theorem cnt_suppsFrom (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : n ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : ∀ i : Fin n, i ∈ S := by
    intro i
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hcard : S.card = n := by
    rw [Finset.eq_univ_of_forall hall]; simp
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS, hcard] at hc
  omega

end RestrictionHelpers

namespace RestrictionHelpers
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end RestrictionHelpers

namespace RestrictionHelpers
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Stat.const false) = Stat.const b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Stat.const b ∈ ins) : ∃ c, (simplify op m ins).2 = Stat.const c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Stat.const false) = Stat.const c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Stat.const false) = Stat.const (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Stat.const false) = Stat.const c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Stat.const false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Stat.const false) ≠ Stat.const c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Stat.const false) = Stat.const b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Stat.const false)
      = Stat.const b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      ((elim n gs (initStats n b, [])).1.getD C.output (Stat.const false)).val
        (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) ≠ Stat.const c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Stat.const false) with
  | const c => exact absurd hst (hout b c)
  | wire j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

end RestrictionHelpers

namespace RestrictionHelpers.PermInputs
open PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end RestrictionHelpers.PermInputs

namespace Value127626AIGNormalize

inductive Op where
  | and | or | andNot | notAnd
  deriving DecidableEq, Repr

def Op.eval : Op → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .andNot, a, b => a && !b
  | .notAnd, a, b => !a && b

def signed (p b : Bool) : Bool := if p then !b else b

def choose : Bool → Bool → Bool → Op × Bool
  | false, false, false => (.and, false)
  | false, false, true => (.andNot, false)
  | false, true, false => (.notAnd, false)
  | false, true, true => (.or, true)
  | true, false, false => (.or, false)
  | true, false, true => (.notAnd, true)
  | true, true, false => (.andNot, true)
  | true, true, true => (.and, true)

theorem zero (op : Op) : op.eval false false = false := by cases op <;> rfl

theorem signed_flip : ∀ p b, (!(signed p b)) = signed (!p) b := by decide +kernel

theorem normalize : ∀ o p q a b : Bool,
    (if o then signed p a || signed q b else signed p a && signed q b) =
    signed (choose o p q).2 ((choose o p q).1.eval a b) := by decide +kernel

theorem firstHasControl : ∀ op : Op, ∃ c d : Bool, ∀ b : Bool, op.eval c b = d := by
  intro op
  cases op <;> first | exact ⟨false, false, by decide +kernel⟩ |
    exact ⟨true, true, by decide +kernel⟩ | exact ⟨true, false, by decide +kernel⟩

theorem secondHasControl : ∀ op : Op, ∃ c d : Bool, ∀ a : Bool, op.eval a c = d := by
  intro op
  cases op <;> first | exact ⟨false, false, by decide +kernel⟩ |
    exact ⟨true, true, by decide +kernel⟩ | exact ⟨true, false, by decide +kernel⟩

def Unary := Sum Bool Bool

def evalUnary (u : Unary) (a : Bool) : Bool :=
  match u with
  | .inl b => b
  | .inr b => signed b a

def freezeLeft : Op → Bool → Unary
  | .and, false => .inl false
  | .and, true => .inr false
  | .or, false => .inr false
  | .or, true => .inl true
  | .andNot, false => .inl false
  | .andNot, true => .inr true
  | .notAnd, false => .inr false
  | .notAnd, true => .inl false

def freezeRight : Op → Bool → Unary
  | .and, false => .inl false
  | .and, true => .inr false
  | .or, false => .inr false
  | .or, true => .inl true
  | .andNot, false => .inr false
  | .andNot, true => .inl false
  | .notAnd, false => .inl false
  | .notAnd, true => .inr true

theorem eval_freezeLeft (o : Op) : ∀ a b : Bool, evalUnary (freezeLeft o a) b = o.eval a b := by
  cases o <;> decide +kernel

theorem eval_freezeRight (o : Op) : ∀ a b : Bool, evalUnary (freezeRight o b) a = o.eval a b := by
  cases o <;> decide +kernel

end Value127626AIGNormalize

namespace Value127626AIGEmit
open Value127626AIGNormalize

inductive Wire where
  | const (v : Bool)
  | index (i : Nat) (phase : Bool)
  deriving Repr

def Wire.eval (w : Wire) (xs : List Bool) : Bool :=
  match w with
  | .const v => v
  | .index i phase => signed phase (xs.getD i false)

def Wire.live (w : Wire) (n : Nat) : Prop :=
  match w with
  | .const _ => True
  | .index i _ => i < n

def Wire.negate : Wire → Wire
  | .const v => .const (!v)
  | .index i p => .index i (!p)

theorem flipEval (w : Wire) (xs : List Bool) :
    w.negate.eval xs = !(w.eval xs) := by
  cases w with
  | const v => rfl
  | index i p => exact (signed_flip p (xs.getD i false)).symm

theorem preserve (w : Wire) (xs ext : List Bool) (hw : w.live xs.length) :
    w.eval (xs ++ ext) = w.eval xs := by
  cases w with
  | const v => rfl
  | index i p => exact congrArg (signed p) (List.getD_append _ _ _ _ hw)

structure Gate where
  op : Op
  a : Nat
  b : Nat

def Gate.eval (g : Gate) (xs : List Bool) : Bool :=
  g.op.eval (xs.getD g.a false) (xs.getD g.b false)

def opEval (o a b : Bool) : Bool := if o then a || b else a && b

def constantJoin (o a : Bool) (b : Wire) : Wire :=
  if o = a then .const a else b

theorem eval_constantJoin : ∀ (o a : Bool) (b : Wire) (l : List Bool),
    (constantJoin o a b).eval l = opEval o a (b.eval l) := by
  intro o a
  cases o <;> cases a <;> simp [constantJoin, opEval, Wire.eval]

theorem opComm (o a b : Bool) : opEval o a b = opEval o b a := by
  cases o <;> cases a <;> cases b <;> rfl

def emit (n : Nat) (o : Bool) (a b : Wire) : Option Gate × Wire :=
  match a, b with
  | .const a, b => (none, constantJoin o a b)
  | a, .const b => (none, constantJoin o b a)
  | .index a p, .index b q =>
     let (g,s) := choose o p q
     (some ⟨g, a, b⟩, .index n s)

def appendIf (xs : List Bool) (g : Option Gate) : List Bool :=
  match g with
  | none => xs
  | some g => xs ++ [g.eval xs]

theorem getD_last (xs : List Bool) (b : Bool) :
    (xs ++ [b]).getD xs.length false = b := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem emitEval (xs : List Bool) (o : Bool) (a b : Wire) :
    (emit xs.length o a b).2.eval (appendIf xs (emit xs.length o a b).1) =
      opEval o (a.eval xs) (b.eval xs) := by
  cases a with
  | const a => exact eval_constantJoin o a b xs
  | index a p =>
    cases b with
    | const b =>
      exact (eval_constantJoin o b (.index a p) xs).trans (opComm _ _ _)
    | index b q =>
      have ee := (normalize o p q (xs.getD a false) (xs.getD b false)).symm
      cases he : choose o p q with
      | mk op s =>
        rw [he] at ee
        simpa [emit, he, appendIf, Wire.eval, Gate.eval, getD_last, opEval] using ee

theorem live_constantJoin (n : Nat) (o a : Bool) (b : Wire) (hb : b.live n) :
    (constantJoin o a b).live n := by
  by_cases h : o = a
  · simp [constantJoin, h, Wire.live]
  · simpa only [constantJoin, if_neg h] using hb

theorem live_emit (xs : List Bool) (o : Bool) (a b : Wire)
    (ha : a.live xs.length) (hb : b.live xs.length) :
    (emit xs.length o a b).2.live (appendIf xs (emit xs.length o a b).1).length := by
  cases a with
  | const a => exact live_constantJoin xs.length o a b hb
  | index a p =>
    cases b with
    | const b => exact live_constantJoin xs.length o b (.index a p) ha
    | index b q =>
      cases he : choose o p q
      simp [emit, he, appendIf, Wire.live]

end Value127626AIGEmit

namespace Value127626AIGStep
open Value127626AIGNormalize Value127626AIGEmit
open PEqualNP.CircuitLowerBounds

def compile (n : Nat) (w : Nat → Wire) (g : PEqualNP.CircuitLowerBounds.Gate) :
    Option Value127626AIGEmit.Gate × Wire :=
  match g.op with
  | .not => (none, (g.inputs.head?.map w |>.getD (.const false)).negate)
  | .and =>
    match g.inputs with
    | [] => (none, .const true)
    | [a] => (none, w a)
    | a :: b :: _ => emit n false (w a) (w b)
  | .or =>
    match g.inputs with
    | [] => (none, .const false)
    | [a] => (none, w a)
    | a :: b :: _ => emit n true (w a) (w b)
  | _ => (none, .const false)

theorem exactStep (xs : List Bool) (w : Nat → Wire) (g : PEqualNP.CircuitLowerBounds.Gate)
    (ops : g.op = .and ∨ g.op = .or ∨ g.op = .not) (len : g.inputs.length ≤ 2) :
    let c := compile xs.length w g
    c.2.eval (appendIf xs c.1) = g.op.eval (g.inputs.map (fun i => (w i).eval xs)) := by
  obtain ⟨op, ins⟩ := g
  rcases ops with e | e | e
  · change op = .and at e
    subst op
    cases ins with
    | nil => rfl
    | cons a tt =>
      cases tt with
      | nil => simp [compile, appendIf, GateOp.eval]
      | cons b tt =>
        cases tt with
        | nil => simpa [compile, GateOp.eval, opEval] using emitEval xs false (w a) (w b)
        | cons c tt => simp at len
  · change op = .or at e
    subst op
    cases ins with
    | nil => rfl
    | cons a tt =>
      cases tt with
      | nil => simp [compile, appendIf, GateOp.eval]
      | cons b tt =>
        cases tt with
        | nil => simpa [compile, GateOp.eval, opEval] using emitEval xs true (w a) (w b)
        | cons c tt => simp at len
  · change op = .not at e
    subst op
    cases ins with
    | nil => rfl
    | cons a tt => simpa [compile, appendIf, GateOp.eval] using flipEval (w a) xs

theorem noBinaryForNot (n : Nat) (w : Nat → Wire) (g : PEqualNP.CircuitLowerBounds.Gate)
    (e : g.op = .not) : (compile n w g).1 = none := by
  simp [compile, e]

theorem liveStep (xs : List Bool) (w : Nat → Wire) (g : PEqualNP.CircuitLowerBounds.Gate)
    (hw : ∀ i, (w i).live xs.length)
    (ops : g.op = .and ∨ g.op = .or ∨ g.op = .not) :
    let c := compile xs.length w g
    c.2.live (appendIf xs c.1).length := by
  obtain ⟨op, ins⟩ := g
  rcases ops with e | e | e
  · change op = .and at e
    subst op
    cases ins with
    | nil => trivial
    | cons a tt =>
      cases tt with
      | nil => exact hw a
      | cons b tt => exact live_emit xs false (w a) (w b) (hw a) (hw b)
  · change op = .or at e
    subst op
    cases ins with
    | nil => trivial
    | cons a tt =>
      cases tt with
      | nil => exact hw a
      | cons b tt => exact live_emit xs true (w a) (w b) (hw a) (hw b)
  · change op = .not at e
    subst op
    cases ins with
    | nil => trivial
    | cons a tt =>
      have ha := hw a
      cases h : w a <;> simp_all [compile, appendIf, Wire.negate, Wire.live]

end Value127626AIGStep

namespace Value127626AIGInvariant
open Value127626AIGEmit Value127626AIGStep

def Inv (xs : List Bool) (ws : List Wire) (ys : List Bool) : Prop :=
    xs.length = ws.length ∧ ∀ i, let a := ws.getD i (.const false)
    a.live ys.length ∧ a.eval ys = xs.getD i false

theorem last {A : Type} (xs : List A) (a d : A) :
    (xs ++ [a]).getD xs.length d = a := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem keep {A : Type} (xs : List A) (a d : A) (i : Nat) (ne : i ≠ xs.length) :
    (xs ++ [a]).getD i d = xs.getD i d := by
  rcases lt_or_gt_of_ne ne with hlo | hhi
  · exact List.getD_append _ _ _ _ hlo
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem live_extend (w : Wire) (xs ext : List Bool) (h : w.live xs.length) :
    w.live (xs ++ ext).length := by
  cases w with
  | const a => trivial
  | index a p => simp [Wire.live] at h ⊢; omega

theorem appended (w : Wire) (xs : List Bool) (g : Option Gate) (h : w.live xs.length) :
    w.live (appendIf xs g).length ∧ w.eval (appendIf xs g) = w.eval xs := by
  cases g with
  | none => exact ⟨h,rfl⟩
  | some g => exact ⟨live_extend w xs [g.eval xs] h, preserve w xs [g.eval xs] h⟩

theorem simulates (xs : List Bool) (ws : List Wire) (ys : List Bool) (h : Inv xs ws ys)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (ops : g.op = .and ∨ g.op = .or ∨ g.op = .not) (len : g.inputs.length ≤ 2) :
    let c := compile ys.length (fun i => ws.getD i (.const false)) g
    Inv (xs ++ [g.op.eval (g.inputs.map (fun i => xs.getD i false))])
        (ws ++ [c.2]) (appendIf ys c.1) := by
  let c := compile ys.length (fun i => ws.getD i (.const false)) g
  refine ⟨by simp [h.1], ?_⟩
  intro i
  by_cases hi : i = ws.length
  · have hj : i = xs.length := hi.trans h.1.symm
    change ((ws ++ [c.2]).getD i (.const false)).live (appendIf ys c.1).length ∧
       ((ws ++ [c.2]).getD i (.const false)).eval (appendIf ys c.1) =
       (xs ++ [g.op.eval (g.inputs.map (fun j => xs.getD j false))]).getD i false
    rw [hi, last, ← h.1, last]
    refine ⟨liveStep ys _ g (fun j => (h.2 j).1) ops, ?_⟩
    rw [exactStep ys _ g ops len]
    apply congrArg g.op.eval
    exact List.map_congr_left (fun j _ => (h.2 j).2)
  · change ((ws ++ [c.2]).getD i (.const false)).live (appendIf ys c.1).length ∧
       ((ws ++ [c.2]).getD i (.const false)).eval (appendIf ys c.1) =
       (xs ++ [g.op.eval (g.inputs.map (fun j => xs.getD j false))]).getD i false
    rw [keep ws _ _ _ hi, keep xs _ _ _ (by simpa only [h.1])]
    have hh := appended (ws.getD i (.const false)) ys c.1 (h.2 i).1
    exact ⟨hh.1, hh.2.trans (h.2 i).2⟩

end Value127626AIGInvariant

namespace Value127626AIGCompiler
open Value127626AIGEmit Value127626AIGStep Value127626AIGInvariant
abbrev OG := PEqualNP.CircuitLowerBounds.Gate
abbrev OO := PEqualNP.CircuitLowerBounds.GateOp
local instance : DecidableEq PEqualNP.CircuitLowerBounds.GateOp :=
  PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq

def ob (xs : List Bool) (g : OG) : List Bool :=
   xs ++ [g.op.eval (g.inputs.map (fun i => xs.getD i false))]

def ab (xs : List Bool) (g : Gate) : List Bool := xs ++ [g.eval xs]

def go (n : Nat) (w : List Wire) : List OG → List Gate × List Wire
  | [] => ([],w)
  | g :: gs =>
    let (og, u) := compile n (fun i => w.getD i (.const false)) g
    match og with
    | none => go n (w ++ [u]) gs
    | some g' =>
      let (p,v) := go (n+1) (w ++ [u]) gs
      (g'::p,v)

theorem allSim (gs : List OG) (xs : List Bool) (ws : List Wire) (ys : List Bool)
    (h : Inv xs ws ys)
    (ok : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    let out := go ys.length ws gs
    Inv (gs.foldl ob xs) out.2 (out.1.foldl ab ys) := by
  induction gs generalizing xs ws ys with
  | nil => exact h
  | cons g gs ih =>
    have hg := ok g (by simp)
    have hh := simulates xs ws ys h g hg.1 hg.2
    have rest : ∀ gg ∈ gs, (gg.op = .and ∨ gg.op = .or ∨ gg.op = .not) ∧ gg.inputs.length ≤ 2 :=
      fun gg hm => ok gg (by simp [hm])
    cases he : compile ys.length (fun i => ws.getD i (.const false)) g with
    | mk ug w =>
      cases ug with
      | none =>
        simp only [he, appendIf, Prod.snd, Prod.fst] at hh
        simpa only [go, he, List.foldl_cons] using ih (ob xs g) (ws ++ [w]) ys hh rest
      | some ag =>
        simp only [he, appendIf, Prod.snd, Prod.fst] at hh
        simpa only [go, he, ab, List.length_append, List.length_cons, List.length_nil, List.foldl_cons] using ih (ob xs g) (ws ++ [w]) (ab ys ag) hh rest

def cost (gs : List OG) : Nat := (gs.filter (fun (g : OG) => !(decide (g.op = PEqualNP.CircuitLowerBounds.GateOp.not)))).length

theorem atMostCost (gs : List OG) (n : Nat) (ws : List Wire) :
    (go n ws gs).1.length ≤ cost gs := by
  induction gs generalizing n ws with
  | nil => simp [go,cost]
  | cons g gs ih =>
    cases he : compile n (fun i => ws.getD i (.const false)) g with
    | mk ug w =>
      cases ug with
      | none =>
        have H := ih n (ws ++ [w])
        have hh : cost gs ≤ cost (g :: gs) := by
          by_cases ee : g.op = .not <;> simp [cost, ee]
        simpa only [go, he] using H.trans hh
      | some ag =>
        have no : g.op ≠ .not := by
          intro e
          have bad := noBinaryForNot n (fun i => ws.getD i (.const false)) g e
          simp only [he, Prod.fst, Option.some_ne_none] at bad
        have H := Nat.add_le_add_right (ih (n+1) (ws ++ [w])) 1
        simpa only [go, he, cost, List.filter_cons, no, decide_false, Bool.not_false, if_true, List.length_cons, Prod.fst] using H

end Value127626AIGCompiler

namespace Value127626Negation
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem run_nil (w : List Bool) : run [] w = w := rfl

theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) : ∀ w : List Bool, (run gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [run_nil]
  | cons g gs ih => intro w; rw [run_cons, ih]; simp; omega

theorem run_prefix (gs : List Gate) : ∀ w : List Bool, ∃ ext, run gs w = w ++ ext := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run_nil]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨e, he⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ e, by
      rw [run_cons, he, List.append_assoc]⟩

theorem run_old (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨e, he⟩ := run_prefix gs w
  rw [he, List.getD_append _ _ _ _ h]

theorem getD_snoc (w : List Bool) (v : Bool) : (w ++ [v]).getD w.length false = v := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

theorem getD_snoc_ne (w : List Bool) (v : Bool) (k : ℕ) (h : k ≠ w.length) :
    (w ++ [v]).getD k false = w.getD k false := by
  rcases lt_or_gt_of_ne h with h | h
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

def nots (gs : List Gate) : ℕ := PEqualNP.NotBracket.notCount ⟨gs, 0⟩

theorem nots_append (a b : List Gate) : nots (a ++ b) = nots a + nots b := by
  simp [nots, PEqualNP.NotBracket.notCount, List.filter_append]

theorem rises (u : ℕ → Bool) (B : Finset ℕ) : ∀ m, (∀ i < m, i ∉ B → u i = true → u (i+1) = true) →
    ((Finset.range m).filter (fun i => u i = false ∧ u (i+1) = true)).card + (if u 0 = true then 1 else 0)
      ≤ ((Finset.range m).filter (fun i => i ∈ B)).card + (if u m = true then 1 else 0) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    rw [Finset.card_filter, Finset.card_filter] at h1 ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases hB : m ∈ B
    · cases hm : u m <;> cases hm1 : u (m+1) <;> simp [hm, hm1, hB] at h1 ⊢ <;> omega
    · cases hm : u m <;> cases hm1 : u (m+1) <;> simp [hm, hm1, hB] at h1 h2 ⊢ <;> omega

theorem markov (m N : ℕ) (x : ℕ → List Bool) (hlen : ∀ i, (x i).length = N)
    (hx : ∀ i < m, ∀ k, (x i).getD k false = true → (x (i+1)).getD k false = true) (gs : List Gate) :
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    ∃ B : Finset ℕ, B.card + 1 ≤ 2 ^ nots gs ∧ ∀ i < m, i ∉ B → ∀ k,
      (run gs (x i)).getD k false = true → (run gs (x (i+1))).getD k false = true := by
  induction gs using List.reverseRecOn with
  | nil => intro _; exact ⟨∅, by simp [nots, PEqualNP.NotBracket.notCount], fun i hi _ k => hx i hi k⟩
  | append_singleton gs g ih =>
    intro hops
    obtain ⟨B, hB, hmono⟩ := ih (fun g' hg' => hops g' (List.mem_append_left _ hg'))
    have hg := hops g (by simp)
    have hL : ∀ i, (run gs (x i)).length = N + gs.length := fun i => by rw [run_length, hlen]
    have hstep : ∀ i, run (gs ++ [g]) (x i) = run gs (x i) ++
        [g.op.eval (g.inputs.map fun j => (run gs (x i)).getD j false)] := fun i => by
      rw [run_append, run_cons, run_nil]
    have key : ∀ B' : Finset ℕ, B ⊆ B' → (∀ i < m, i ∉ B' →
          g.op.eval (g.inputs.map fun j => (run gs (x i)).getD j false) = true →
          g.op.eval (g.inputs.map fun j => (run gs (x (i+1))).getD j false) = true) →
        ∀ i < m, i ∉ B' → ∀ k, (run (gs ++ [g]) (x i)).getD k false = true →
          (run (gs ++ [g]) (x (i+1))).getD k false = true := by
      intro B' hsub hnew i hi hiB k
      rw [hstep, hstep]
      by_cases hk : k = N + gs.length
      · have e1 : k = (run gs (x i)).length := by rw [hL]; exact hk
        have e2 : k = (run gs (x (i+1))).length := by rw [hL]; exact hk
        intro h
        rw [e1, getD_snoc] at h
        rw [e2, getD_snoc]
        exact hnew i hi hiB h
      · rw [getD_snoc_ne _ _ _ (by rw [hL]; exact hk), getD_snoc_ne _ _ _ (by rw [hL]; exact hk)]
        exact hmono i hi (fun h => hiB (hsub h)) k
    rcases hg with hg | hg | hg
    · refine ⟨B, ?_, key B (Finset.Subset.refl _) ?_⟩
      · rw [nots_append]; simpa [nots, PEqualNP.NotBracket.notCount, hg] using hB
      · intro i hi hiB h
        simp only [hg, GateOp.eval, List.all_eq_true, List.mem_map] at h ⊢
        rintro b ⟨j, hj, rfl⟩
        exact hmono i hi hiB j (h _ ⟨j, hj, rfl⟩)
    · refine ⟨B, ?_, key B (Finset.Subset.refl _) ?_⟩
      · rw [nots_append]; simpa [nots, PEqualNP.NotBracket.notCount, hg] using hB
      · intro i hi hiB h
        simp only [hg, GateOp.eval, List.any_eq_true, List.mem_map] at h ⊢
        obtain ⟨b, ⟨j, hj, rfl⟩, hb⟩ := h
        exact ⟨_, ⟨j, hj, rfl⟩, hmono i hi hiB j hb⟩
    · obtain ⟨u, hu⟩ : ∃ u : ℕ → Bool, u = fun i =>
          (g.inputs.map fun j => (run gs (x i)).getD j false).headD false := ⟨_, rfl⟩
      have humono : ∀ i < m, i ∉ B → u i = true → u (i+1) = true := by
        intro i hi hiB
        rw [hu]
        cases hin : g.inputs with
        | nil => simp
        | cons j t => simpa using hmono i hi hiB j
      refine ⟨B ∪ (Finset.range m).filter (fun i => u i = false ∧ u (i+1) = true), ?_,
        key _ Finset.subset_union_left ?_⟩
      · have h1 := rises u B m humono
        have h2 : ((Finset.range m).filter (fun i => i ∈ B)).card ≤ B.card :=
          Finset.card_le_card (fun i hi => (Finset.mem_filter.1 hi).2)
        have h3 := Finset.card_union_le B ((Finset.range m).filter (fun i => u i = false ∧ u (i+1) = true))
        have h4 : (if u m = true then 1 else 0) ≤ 1 := by split <;> omega
        have h5 : nots (gs ++ [g]) = nots gs + 1 := by rw [nots_append]; simp [nots, PEqualNP.NotBracket.notCount, hg]
        rw [h5, pow_succ]; omega
      · intro i hi hiB h
        have e : ∀ i, g.op.eval (g.inputs.map fun j => (run gs (x i)).getD j false) = !(u i) := by
          intro i; rw [hu, hg]; rfl
        rw [e] at h ⊢
        cases h1 : u (i+1)
        · rfl
        · exact absurd (Finset.mem_union_right B (Finset.mem_filter.2
            ⟨Finset.mem_range.2 hi, by simpa using h, h1⟩)) hiB

theorem falls (C : Circuit) (m N : ℕ) (x : ℕ → List Bool) (hlen : ∀ i, (x i).length = N)
    (hx : ∀ i < m, ∀ k, (x i).getD k false = true → (x (i+1)).getD k false = true)
    (hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (F : Finset ℕ) (hF : ∀ i ∈ F, i < m ∧ C.eval (x i) = true ∧ C.eval (x (i+1)) = false) :
    F.card + 1 ≤ 2 ^ nots C.gates := by
  obtain ⟨B, hB, hmono⟩ := markov m N x hlen hx C.gates hops
  have hsub : F ⊆ B := by
    intro i hi
    obtain ⟨him, h1, h2⟩ := hF i hi
    by_contra hiB
    have h3 : C.eval (x (i+1)) = true := hmono i him hiB C.output h1
    rw [h2] at h3
    exact Bool.false_ne_true h3
  have := Finset.card_le_card hsub
  omega

end Value127626Negation

namespace Value127626AIGFinish
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Value127626AIGCompiler
local instance : DecidableEq PEqualNP.CircuitLowerBounds.GateOp :=
  PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq

theorem counts (gs : List OG) :
    cost gs + PEqualNP.NotBracket.notCount ⟨gs, 0⟩ = gs.length := by
  change (gs.filter (fun (g : OG) => !(decide (g.op = GateOp.not)))).length +
      (gs.filter (fun (g : OG) => decide (g.op = GateOp.not))).length = gs.length
  rw [Nat.add_comm]
  exact (List.length_eq_length_filter_add (l := gs) (fun g => decide (g.op = GateOp.not))).symm

end Value127626AIGFinish

namespace Value127626Lower9

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open RestrictionHelpers

def F (n t : Nat) (x : Fin n → Bool) : Bool := t.testBit (tableIndex x)

def infSize {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) : Prop :=
  ∀ s, HasCircuitSize n f s → k≤s

theorem perm_lower {n k : Nat} {f g : (Fin n → Bool) → Bool} (p : Fin n → Fin n)
    (e : ∀ x, f (x ∘ p)=g x) (lo : infSize g k) : infSize f k := by
  intro s hs
  have hl := PermInputs.relabel_size p f s hs
  exact lo s (by simpa only [funext e] using hl)

theorem oneLower {n k : Nat} {f : (Fin (n+1) → Bool) → Bool} {g : (Fin n → Bool) → Bool}
    (p : Fin (n+1) → Fin (n+1)) (b : Bool) (pos : 0<k)
    (hdep : ∃ x, f ((Function.update x (Fin.last n) (!x (Fin.last n))) ∘ p) ≠ f (x ∘ p))
    (hnc : ∃ x y, f (Fin.snoc x b ∘ p) ≠ f (Fin.snoc y b ∘ p))
    (eq : ∀ x, f (Fin.snoc x b ∘ p)=g x)
    (lo : infSize g k) : infSize f (k+1) := by
  intro s hs
  by_contra! h
  obtain ⟨C,h1,h2,h3⟩ := hs
  have hs' : HasCircuitSize (n+1) f ((k-1)+1) := ⟨C,h1,by omega,h3⟩
  have h' := PermInputs.relabel_size p f ((k-1)+1) hs'
  have z := gate_elim n (fun x => f (x ∘ p)) b (k-1) hdep hnc h'
  have z' : HasCircuitSize n g (k-1) := by simpa only [funext eq] using z
  have zz := lo _ z'
  omega

theorem twoLower {n k : Nat} {f : (Fin (n+1) → Bool) → Bool} (g : Bool → (Fin n → Bool) → Bool)
    (p : Fin (n+1) → Fin (n+1))
    (hdep : ∃ x, f ((Function.update x (Fin.last n) (!x (Fin.last n))) ∘ p) ≠ f (x ∘ p))
    (hnc : ∀ b, ∃ x y, f (Fin.snoc x b ∘ p) ≠ f (Fin.snoc y b ∘ p))
    (eq : ∀ b x, f (Fin.snoc x b ∘ p)=g b x)
    (lo : ∀ b, infSize (g b) k) : infSize f (k+2) := by
  intro s hs
  have h' := PermInputs.relabel_size p f s hs
  obtain ⟨b,r,hv,z⟩ := gate_elim_two n (fun x => f (x ∘ p)) s hdep hnc h'
  have z' : HasCircuitSize n (g b) r := by simpa only [funext (eq b)] using z
  have e := lo b r z'
  omega

end Value127626Lower9

namespace Value129164Upper11
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target (x : Fin 6 → Bool) : Bool := Nat.testBit 16129585749276740727 (tableIndex x)
def witness : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.and, [7, 9]⟩,
    ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [12, 15]⟩], 16⟩
theorem upper : HasCircuitSize 6 target 11 := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [FanInTwo, witness]
end Value129164Upper11

namespace Value129164CofNotCount
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Value127626Negation (falls nots)
namespace T47525
def target (x : Fin 4 → Bool) : Bool := Nat.testBit 47525 (tableIndex x)
def sample (i : Nat) (j : Fin 4) : Bool :=
  (if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 12 else 14).testBit j.val

def input (i : Nat) : List Bool := List.ofFn (sample i)

theorem atLeastTwoNots (C : Circuit) (hF : FanInTwo C)
    (h : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = target x) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  have he (i : Nat) : C.eval (input i) = target (sample i) := h _
  have h37 : C.eval (input 0) = true := (he 0).trans (by decide +kernel)
  have h53 : C.eval (input 1) = false := (he 1).trans (by decide +kernel)
  have h55 : C.eval (input 2) = true := (he 2).trans (by decide +kernel)
  have h63 : C.eval (input 3) = false := (he 3).trans (by decide +kernel)
  have mm := falls C 3 4 input (by intro i; simp [input])
    (by
      intro i hi k
      by_cases hk : k < 4
      · interval_cases i <;> interval_cases k <;> decide +kernel
      · rw [List.getD_eq_default _ _ (by simp [input]; omega)]
        simp) (by
    intro g hg
    have e := (hF g hg).1
    simpa using e) {0, 2} (by
    intro i hi
    have hh : i = 0 ∨ i = 2 := by simpa using hi
    rcases hh with rfl | rfl
    · exact ⟨by decide, h37, h53⟩
    · exact ⟨by decide, h55, h63⟩)
  have hn : 3 ≤ 2 ^ PEqualNP.NotBracket.notCount C := by
    simpa [nots, PEqualNP.NotBracket.notCount] using mm
  by_contra! hb
  interval_cases PEqualNP.NotBracket.notCount C <;> simp_all
end T47525
namespace T47529
def target (x : Fin 4 → Bool) : Bool := Nat.testBit 47529 (tableIndex x)
def sample (i : Nat) (j : Fin 4) : Bool :=
  (if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 12 else 14).testBit j.val

def input (i : Nat) : List Bool := List.ofFn (sample i)

theorem atLeastTwoNots (C : Circuit) (hF : FanInTwo C)
    (h : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = target x) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  have he (i : Nat) : C.eval (input i) = target (sample i) := h _
  have h37 : C.eval (input 0) = true := (he 0).trans (by decide +kernel)
  have h53 : C.eval (input 1) = false := (he 1).trans (by decide +kernel)
  have h55 : C.eval (input 2) = true := (he 2).trans (by decide +kernel)
  have h63 : C.eval (input 3) = false := (he 3).trans (by decide +kernel)
  have mm := falls C 3 4 input (by intro i; simp [input])
    (by
      intro i hi k
      by_cases hk : k < 4
      · interval_cases i <;> interval_cases k <;> decide +kernel
      · rw [List.getD_eq_default _ _ (by simp [input]; omega)]
        simp) (by
    intro g hg
    have e := (hF g hg).1
    simpa using e) {0, 2} (by
    intro i hi
    have hh : i = 0 ∨ i = 2 := by simpa using hi
    rcases hh with rfl | rfl
    · exact ⟨by decide, h37, h53⟩
    · exact ⟨by decide, h55, h63⟩)
  have hn : 3 ≤ 2 ^ PEqualNP.NotBracket.notCount C := by
    simpa [nots, PEqualNP.NotBracket.notCount] using mm
  by_contra! hb
  interval_cases PEqualNP.NotBracket.notCount C <;> simp_all
end T47529
end Value129164CofNotCount

namespace Value129164Lower11Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Value127626Lower9
theorem middle (a : infSize (F 4 47525) 8) (b : infSize (F 4 47529) 8) :
    infSize (F 5 3114908069) 10 := by
  apply twoLower (fun b => if b then F 4 47529 else F 4 47525) (![0,1,2,3,4])
  · exact ⟨(fun j => (2:Nat).testBit j.val), by decide +kernel⟩
  · intro b
    cases b
    · exact ⟨(fun j => (0:Nat).testBit j.val), (fun j => (1:Nat).testBit j.val), by decide +kernel⟩
    · exact ⟨(fun j => (0:Nat).testBit j.val), (fun j => (1:Nat).testBit j.val), by decide +kernel⟩
  · decide +kernel
  · intro x
    cases x
    · exact a
    · exact b
theorem lower (a : infSize (F 4 47525) 8) (b : infSize (F 4 47529) 8) :
    infSize (F 6 16129585749276740727) 11 := by
  apply oneLower ![5,0,1,2,3,4] true (by decide : 0<10) _ _ _ (middle a b)
  · exact ⟨(fun j => (1:Nat).testBit j.val), by decide +kernel⟩
  · exact ⟨(fun j => (0:Nat).testBit j.val), (fun j => (1:Nat).testBit j.val), by decide +kernel⟩
  · decide +kernel
theorem exact_of_cofactors (a : infSize (F 4 47525) 8) (b : infSize (F 4 47529) 8) :
    HasCircuitSize 6 (F 6 16129585749276740727) 11 ∧ infSize (F 6 16129585749276740727) 11 :=
  ⟨Value129164Upper11.upper, lower a b⟩
end Value129164Lower11Bridge

namespace Value129164AIGEnum

abbrev Word := BitVec 16

def meets (t a b : Word) : Bool :=
  (a &&& b == t) || (a ||| b == t) || (a &&& (~~~ b) == t) || (b &&& (~~~ a) == t)

def couldFinish (t a : Word) : Bool :=
  (a &&& t == t) || (a &&& t == a) || (a &&& t == 0)

def poolWith (a b : Word) : List Word :=
  [a &&& b, a ||| b, a &&& (~~~ b), b &&& (~~~ a)]

def addMoves : List Word → List Word
  | [] => []
  | a::xs => xs.flatMap (poolWith a) ++ addMoves xs

def inputWords : List Word := [43690,52428,61680,65280]

def checkTwo (t : Word) (ws : List Word) : Bool :=
  let final := ws.filter (couldFinish t)
  (final.any (fun a => final.any (meets t a))) ||
  (if final.isEmpty then false else
    (addMoves ws).any (fun w => final.any (meets t w)))

def check (t : Word) : Nat → List Word → Bool
  | 0, ws => ws.contains t
  | 1, ws => ws.contains t || ws.any (fun a => ws.any (meets t a))
  | 2, ws => ws.contains t || checkTwo t ws
  | k+3, ws => ws.contains t || (addMoves ws).any (fun w => w != 0 &&
        !(ws.contains w) && check t (k+2) (w::ws))

end Value129164AIGEnum

namespace Value129164AIGEnum

theorem meets_comm (t a b : Word) : meets t a b = meets t b a := by
  simp only [meets, BitVec.and_comm b a, BitVec.or_comm b a]
  cases (a &&& b == t) <;> cases (a ||| b == t) <;>
    cases (a &&& ~~~b == t) <;> cases (b &&& ~~~a == t) <;> rfl

theorem couldFinish_of_meets (t a b : Word) (h : meets t a b = true) :
    couldFinish t a = true := by
  simp only [meets, Bool.or_eq_true, beq_iff_eq] at h
  simp only [couldFinish, Bool.or_eq_true, beq_iff_eq]
  rcases h with ((e|e)|e)|e
  · subst t
    exact Or.inl (Or.inl (by simp [←BitVec.and_assoc]))
  · subst t
    apply Or.inl
    apply Or.inr
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j hj
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or]
    cases a.getLsbD j <;> cases b.getLsbD j <;> simp
  · subst t
    exact Or.inl (Or.inl (by simp [←BitVec.and_assoc]))
  · subst t
    apply Or.inr
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j hj
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,hj,decide_true,Bool.true_and]
    cases a.getLsbD j <;> cases b.getLsbD j <;> simp

theorem meets_of_move (t a b : Word) (h : t ∈ poolWith a b) : meets t a b = true := by
  simp [poolWith] at h
  rcases h with e|e|e|e <;> rw [e] <;> simp [meets]

theorem move_of_meets (t a b : Word) (h : meets t a b = true) : t ∈ poolWith a b := by
  simp only [meets, Bool.or_eq_true, beq_iff_eq] at h
  simp only [poolWith, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with ((e|e)|e)|e
  · exact Or.inl e.symm
  · exact Or.inr (Or.inl e.symm)
  · exact Or.inr (Or.inr (Or.inl e.symm))
  · exact Or.inr (Or.inr (Or.inr e.symm))

theorem pool_symm (t a b : Word) (h : t ∈ poolWith a b) : t ∈ poolWith b a := by
  exact move_of_meets _ _ _ ((meets_comm _ _ _).symm.trans (meets_of_move _ _ _ h))

theorem couldFinish_mem (t a : Word) (w : List Word) (h : a ∈ w) (b : Word)
    (ok : meets t a b = true) : a ∈ w.filter (couldFinish t) :=
  List.mem_filter.mpr ⟨h,couldFinish_of_meets _ _ _ ok⟩

theorem addMoves_complete (t a b : Word) (ws : List Word) (ha : a ∈ ws) (hb : b ∈ ws)
    (ne : a ≠ b) (e : meets t a b = true) : t ∈ addMoves ws := by
  induction ws with
  | nil => simp at ha
  | cons u q ih =>
    rw [addMoves, List.mem_append]
    rcases List.mem_cons.mp ha with hy|hy
    · subst u
      have h'b : b ∈ q := (List.mem_cons.mp hb).resolve_left (Ne.symm ne)
      exact Or.inl (List.mem_flatMap.mpr ⟨b,h'b,move_of_meets _ _ _ e⟩)
    · rcases List.mem_cons.mp hb with hz|hz
      · subst u
        exact Or.inl (List.mem_flatMap.mpr ⟨a,hy,pool_symm _ _ _ (move_of_meets _ _ _ e)⟩)
      · exact Or.inr (ih hy hz)

end Value129164AIGEnum

namespace Value129164AIGEnum

theorem addMoves_sound (t : Word) (ws : List Word) (h : t ∈ addMoves ws) :
    ∃ a ∈ ws, ∃ b ∈ ws, meets t a b = true := by
  induction ws with
  | nil => simp [addMoves] at h
  | cons a w ih =>
    rw [addMoves, List.mem_append] at h
    rcases h with h|h
    · obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp h
      exact ⟨a,by simp,b,List.mem_cons_of_mem _ hb,meets_of_move _ _ _ ht⟩
    · obtain ⟨b,hb,c,hc,ht⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,c,List.mem_cons_of_mem _ hc,ht⟩

theorem meets_self (t a : Word) (h : meets t a a=true) : t = a ∨ t = 0 := by
  simp only [meets, BitVec.and_self, BitVec.or_self, BitVec.and_not_self, Bool.or_eq_true, beq_iff_eq] at h
  tauto

theorem checkTwo_pair (t a b : Word) (w : List Word) (ha : a ∈ w) (hb : b ∈ w)
    (h : meets t a b = true) : checkTwo t w = true := by
  unfold checkTwo
  apply Bool.or_eq_true_iff.mpr
  apply Or.inl
  exact List.any_eq_true.mpr ⟨a,couldFinish_mem _ _ _ ha b h,List.any_eq_true.mpr
    ⟨b,couldFinish_mem _ _ _ hb a ((meets_comm _ _ _).symm.trans h),h⟩⟩

theorem checkTwo_fresh (t a v : Word) (w : List Word) (ha : a ∈ w)
    (hv : v ∈ addMoves w) (h : meets t v a = true) : checkTwo t w = true := by
  have s : a ∈ w.filter (couldFinish t) :=
    couldFinish_mem _ _ _ ha v ((meets_comm _ _ _).symm.trans h)
  have e : (w.filter (couldFinish t)).isEmpty = false := by
    cases eq : w.filter (couldFinish t) with
    | nil => simp [eq] at s
    | cons b bs => rfl
  unfold checkTwo
  apply Bool.or_eq_true_iff.mpr
  apply Or.inr
  simp only [e, Bool.false_eq_true, if_false]
  exact List.any_eq_true.mpr ⟨v,hv,List.any_eq_true.mpr ⟨a,s,h⟩⟩

theorem check_known (t : Word) (k : Nat) (w : List Word) (h : t ∈ w) : check t k w = true := by
  have c : w.contains t = true := List.contains_iff_mem.mpr h
  match k with
  | 0 => exact c
  | 1 => simp [check,h]
  | 2 => simp [check,h]
  | n+3 => simp [check,h]

theorem check_step (t v : Word) (k : Nat) (w : List Word)
    (tn : t ≠ 0) (m : v ∈ addMoves w) (nz : v ≠ 0) (fresh : v ∉ w)
    (h : check t k (v::w) = true) : check t (k+1) w = true := by
  have hit : check t 1 w = true ∨ t ≠ v := by
    by_cases eq : t=v
    · apply Or.inl
      have ⟨a,ha,b,hb,x⟩ := addMoves_sound t w (by simpa [eq] using m)
      simp only [check,Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,x⟩⟩)
    · exact Or.inr eq
  match k with
  | 0 =>
    have ht : t ∈ v::w := List.contains_iff_mem.mp h
    rcases List.mem_cons.mp ht with eq|old
    · exact hit.resolve_right (fun n=>n eq)
    · exact check_known _ _ _ old
  | 1 =>
    have pair_known : ∀ a∈w,∀ b∈w,meets t a b=true → check t 2 w = true := by
      intro a ha b hb e
      exact Bool.or_eq_true_iff.mpr (Or.inr (checkTwo_pair _ _ _ _ ha hb e))
    have target_new : t=v → check t 2 w=true := by
      intro eq
      have ⟨a,ha,b,hb,x⟩ := addMoves_sound t w (by simpa [eq] using m)
      exact pair_known a ha b hb x
    simp only [check, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
    rcases h with h|⟨a,ha,b,hb,e⟩
    · rcases List.mem_cons.mp h with eq|old
      · exact target_new eq
      · exact check_known _ _ _ old
    · rcases List.mem_cons.mp ha with ea|ha
      · subst a
        rcases List.mem_cons.mp hb with eb|hb
        · subst b
          exact target_new ((meets_self _ _ e).resolve_right tn)
        · exact Bool.or_eq_true_iff.mpr (Or.inr (checkTwo_fresh _ _ _ _ hb m e))
      · rcases List.mem_cons.mp hb with eb|hb
        · subst b
          exact Bool.or_eq_true_iff.mpr (Or.inr (checkTwo_fresh _ _ _ _ ha m ((meets_comm _ _ _).symm.trans e)))
        · exact pair_known a ha b hb e
  | j+2 =>
    have freshb : (!w.contains v) = true := by simp [fresh]
    simp only [check, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne]
    exact Or.inr ⟨v,m,⟨⟨nz,freshb⟩,h⟩⟩

inductive Reach (t : Word) : Nat → List Word → Prop where
  | old {n ws} : t ∈ ws → Reach t n ws
  | step {n ws v} : v ∈ addMoves ws → v≠0 → v∉ws → Reach t n (v::ws) → Reach t (n+1) ws

theorem reach_pad {t : Word} {w : List Word} {m n : Nat} (le : m≤n) : Reach t m w → Reach t n w := by
  intro r
  induction r generalizing n with
  | old h => exact .old h
  | @step m w v hm nz nv r ih =>
    cases n with
    | zero => omega
    | succ n => exact .step hm nz nv (ih (by omega))

theorem check_of_reach {t : Word} {w : List Word} {m : Nat} (nz : t ≠ 0) :
    Reach t m w → check t m w = true := by
  intro r
  induction r with
  | old h => exact check_known _ _ _ h
  | step a b c _ ih => exact check_step _ _ _ _ nz a b c ih

end Value129164AIGEnum

namespace Value129164AIGTrace
open Value129164AIGEnum Value127626AIGEmit Value127626AIGNormalize

def get (w : Word) (i : Nat) : Bool := w.getLsbD i

def eval (op : Op) (a b : Word) : Word :=
  match op with
  | .and => a &&& b
  | .or => a ||| b
  | .andNot => a &&& (~~~b)
  | .notAnd => b &&& (~~~a)

def step (ws : List Word) (g : Gate) : List Word := ws ++ [eval g.op (ws.getD g.a 0) (ws.getD g.b 0)]

theorem bitEval (op : Op) (a b : Word) (i : Nat) (hi : i < 16) :
    get (eval op a b) i = op.eval (get a i) (get b i) := by
  cases op <;> simp [get,eval,Op.eval,hi, Bool.and_comm]

theorem getD_mem (w : List Word) (i : Nat) (h : w.getD i 0 ≠ 0) :
    w.getD i 0 ∈ w := by
  by_cases hl : i < w.length
  · rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  · exact (h (List.getD_eq_default _ _ (by omega))).elim

theorem eval_zero_left (o : Op) (b : Word) : eval o 0 b = 0 ∨ eval o 0 b = b := by
  cases o <;> simp [eval]
  exact Or.inr (BitVec.and_allOnes (x:=b))

theorem eval_zero_right (o : Op) (a : Word) : eval o a 0 = 0 ∨ eval o a 0 = a := by
  cases o <;> simp [eval]
  exact Or.inr (BitVec.and_allOnes (x:=a))

theorem eval_same (o : Op) (a : Word) : eval o a a = 0 ∨ eval o a a = a := by
  cases o <;> simp [eval]

theorem eval_meets (o : Op) (a b : Word) : meets (eval o a b) a b = true := by
  cases o <;> simp [eval,meets]

theorem reachFold (t : Word) (tn : t ≠ 0) (gs : List Gate) (actual pool : List Word)
    (incl : ∀ w ∈ actual, w≠0 → w∈pool)
    (ht : t∈gs.foldl step actual) : Reach t gs.length pool := by
  induction gs generalizing actual pool with
  | nil =>
    exact .old (incl t ht tn)
  | cons g gs ih =>
    let a := actual.getD g.a 0
    let b := actual.getD g.b 0
    let v := eval g.op a b
    have eq : step actual g = actual ++ [v] := rfl
    have tailMem : t∈gs.foldl step (step actual g) := ht
    by_cases zero : v=0
    · apply reach_pad (by simp : gs.length ≤ (g::gs).length)
      apply ih (step actual g) pool _ tailMem
      intro x hx xn
      rw [eq,List.mem_append,List.mem_singleton] at hx
      rcases hx with h|h
      · exact incl x h xn
      · exact (xn (h.trans zero)).elim
    by_cases old : v∈pool
    · apply reach_pad (by simp : gs.length ≤ (g::gs).length)
      apply ih (step actual g) pool _ tailMem
      intro x hx xn
      rw [eq,List.mem_append,List.mem_singleton] at hx
      rcases hx with h|rfl
      · exact incl x h xn
      · exact old
    have an : a≠0 := by
      intro h
      have e : v=0 ∨ v=b := by simpa only [v,h] using eval_zero_left g.op b
      rcases e with e|e
      · exact zero e
      · have bn : b ≠ 0 := fun hh => zero (e.trans hh)
        apply old
        rw [e]
        exact incl b (getD_mem _ _ bn) bn
    have bn : b≠0 := by
      intro h
      have e : v=0 ∨ v=a := by simpa only [v,h] using eval_zero_right g.op a
      rcases e with e|e
      · exact zero e
      · apply old
        rw [e]
        exact incl a (getD_mem _ _ an) an
    have ne : a≠b := by
      intro h
      have e := eval_same g.op a
      rw [h] at e
      rcases e with e|e
      · exact zero (by simpa [v,h] using e)
      · exact old ((show v=b by simpa [v,h] using e) ▸ incl b (getD_mem _ _ bn) bn)
    have m : v∈addMoves pool :=
      addMoves_complete _ _ _ _ (incl a (getD_mem _ _ an) an) (incl b (getD_mem _ _ bn) bn) ne (eval_meets _ _ _)
    refine Reach.step m zero old (ih (step actual g) (v::pool) ?_ tailMem)
    intro x hx xn
    rw [eq,List.mem_append,List.mem_singleton] at hx
    rcases hx with h|rfl
    · exact List.mem_cons_of_mem _ (incl x h xn)
    · exact List.mem_cons_self

def project (i : Nat) (w : List Word) : List Bool := w.map (fun a => get a i)

theorem projectGet (i j : Nat) (w : List Word) :
    (project i w).getD j false = get (w.getD j 0) i := by
  unfold project
  have e : get 0 i = false := by simp [get]
  rw [←e, List.getD_map]

theorem projectStep (i : Nat) (hi : i<16) (w : List Word) (g : Gate) :
    project i (step w g) = Value127626AIGCompiler.ab (project i w) g := by
  simp only [project,step,List.map_append,List.map_cons,List.map_nil,bitEval _ _ _ _ hi]
  change project i w ++ [g.op.eval (get (w.getD g.a 0) i) (get (w.getD g.b 0) i)] =
    project i w ++ [g.op.eval ((project i w).getD g.a false) ((project i w).getD g.b false)]
  rw [projectGet,projectGet]

theorem projectFold (i : Nat) (hi : i<16) (w : List Word) (gs : List Gate) :
    project i (gs.foldl step w) = gs.foldl Value127626AIGCompiler.ab (project i w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih, projectStep _ hi]

end Value129164AIGTrace

namespace Value129164AIGConnect
open Value129164AIGEnum Value129164AIGTrace
open Value127626AIGEmit Value127626AIGCompiler Value127626AIGInvariant
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def init : List Wire := [.index 0 false, .index 1 false, .index 2 false, .index 3 false]

def input (r : Fin 16) (i : Fin 4) : Bool := r.val.testBit i.val

theorem input_index : ∀ r : Fin 16, tableIndex (input r) = r.val := by decide +kernel

theorem projectInputs : ∀ r : Fin 16, project r.val inputWords = List.ofFn (input r) := by
  decide +kernel

theorem inputInv (r : Fin 16) :
    Inv (project r.val inputWords) init (project r.val inputWords) := by
  constructor
  · rfl
  · intro j
    by_cases hj : j < 4
    · interval_cases j <;> simp [init, Wire.live, Wire.eval, Value127626AIGNormalize.signed,
        project, inputWords, List.getD]
    · have hinit : init.getD j (.const false)=.const false :=
        List.getD_eq_default _ _ (by change 4 ≤ j; omega)
      have hxs : (project r.val inputWords).getD j false=false :=
        List.getD_eq_default _ _ (by change 4 ≤ j; omega)
      dsimp only
      rw [hinit,hxs]
      exact ⟨trivial,rfl⟩

theorem getZero (w : List Word) (i : Nat) (h : ∀ x ∈ w, get x 0=false) :
    get (w.getD i 0) 0 = false := by
  by_cases e : w.getD i 0 = 0
  · rw [e]
    rfl
  · exact h _ (getD_mem _ _ e)

theorem allZero (gs : List Value127626AIGEmit.Gate) (w : List Word) (base : ∀ x∈w, get x 0=false) :
    ∀ x ∈ gs.foldl step w, get x 0=false := by
  induction gs generalizing w with
  | nil => exact base
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih (step w g)
    intro x h
    rw [step,List.mem_append,List.mem_singleton] at h
    rcases h with h|rfl
    · exact base _ h
    · rw [bitEval _ _ _ _ (by decide),getZero _ _ base,getZero _ _ base,
         Value127626AIGNormalize.zero]

theorem inputZero : ∀ x∈inputWords, get x 0=false := by
  intro x h
  simp only [inputWords,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem atLeastBinary6 (mask : Nat) (t : Word)
    (tBits : ∀ r : Fin 16, mask.testBit r.val = !(get t r.val))
    (m0 : mask.testBit 0 = true) (m4 : mask.testBit 4 = false)
    (tn : t≠0) (cert : check t 5 inputWords=false)
    (C : Circuit) (hf : FanInTwo C)
    (h : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = mask.testBit (tableIndex x)) :
    6 ≤ cost C.gates := by
  by_contra! bad
  let P := go 4 init C.gates
  let w := P.1.foldl step inputWords
  let out := P.2.getD C.output (.const false)
  have e (r : Fin 16) : out.eval (project r.val w) = mask.testBit r.val := by
    have sim := allSim C.gates (project r.val inputWords) init
      (project r.val inputWords) (inputInv r) hf
    have simpSim : Inv (C.wires (project r.val inputWords)) P.2
        (P.1.foldl ab (project r.val inputWords)) := sim
    rw [←projectFold _ r.isLt] at simpSim
    have ev : out.eval (project r.val w) = C.eval (project r.val inputWords) :=
      (simpSim.2 C.output).2
    rw [ev,projectInputs,h,input_index]
  cases hw : out with
  | const b =>
    have z := e 0
    have q := e 4
    rw [hw] at z q
    change b = mask.testBit 0 at z
    change b = mask.testBit 4 at q
    rw [m0] at z
    rw [m4] at q
    simp_all
  | index i phase =>
    have ph : phase = true := by
      have z := e 0
      rw [hw] at z
      change Value127626AIGNormalize.signed phase ((project 0 w).getD i false) =
        mask.testBit 0 at z
      rw [projectGet,getZero _ _ (allZero P.1 inputWords inputZero),m0] at z
      cases phase <;> simpa [Value127626AIGNormalize.signed] using z
    have raw : w.getD i 0=t := by
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro j hj
      let r : Fin 16 := ⟨j,hj⟩
      have z := e r
      rw [hw,ph] at z
      change (!((project j w).getD i false)) = mask.testBit j at z
      rw [projectGet] at z
      have zt := tBits r
      change mask.testBit j = !(get t j) at zt
      rw [zt] at z
      change get (w.getD i 0) j = get t j
      simpa only [Bool.not_not] using congrArg Bool.not z
    have tm : t∈w := by
      have hz : w.getD i 0≠0 := by rwa [raw]
      simpa only [raw] using getD_mem w i hz
    have rch : Reach t P.1.length inputWords := reachFold _ tn P.1 inputWords inputWords
      (fun _ h _=>h) tm
    have len : P.1.length ≤ 5 :=
      (atMostCost C.gates 4 init).trans (by omega)
    have yes := check_of_reach tn (reach_pad len rch)
    rw [cert] at yes
    contradiction

end Value129164AIGConnect

namespace Value129164AIGRoot18010_0
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no170 : check 18010 4 (170::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no204 : check 18010 4 (204::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no240 : check 18010 4 (240::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no2570 : check 18010 4 (2570::inputWords) = false := by decide +kernel
end Value129164AIGRoot18010_0

namespace Value129164AIGRoot18010_4
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no3084 : check 18010 4 (3084::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no3840 : check 18010 4 (3840::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no8738 : check 18010 4 (8738::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no12336 : check 18010 4 (12336::inputWords) = false := by decide +kernel
end Value129164AIGRoot18010_4

namespace Value129164AIGRoot18010_8
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no13056 : check 18010 4 (13056::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no17476 : check 18010 4 (17476::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no20560 : check 18010 4 (20560::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no21760 : check 18010 4 (21760::inputWords) = false := by decide +kernel
end Value129164AIGRoot18010_8

namespace Value129164AIGRoot18010_12
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no34952 : check 18010 4 (34952::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no41120 : check 18010 4 (41120::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no43520 : check 18010 4 (43520::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no49344 : check 18010 4 (49344::inputWords) = false := by decide +kernel
end Value129164AIGRoot18010_12

namespace Value129164AIGRoot18010_16
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no52224 : check 18010 4 (52224::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no61166 : check 18010 4 (61166::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no61440 : check 18010 4 (61440::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no64250 : check 18010 4 (64250::inputWords) = false := by decide +kernel
end Value129164AIGRoot18010_16

namespace Value129164AIGRoot18010_20
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no64764 : check 18010 4 (64764::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no65450 : check 18010 4 (65450::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no65484 : check 18010 4 (65484::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no65520 : check 18010 4 (65520::inputWords) = false := by decide +kernel
end Value129164AIGRoot18010_20

namespace Value129164AIGCertified18010
open Value129164AIGEnum
theorem checked : check 18010 5 inputWords=false := by
  change (inputWords.contains 18010 || (addMoves inputWords).any
    (fun w => w != 0 && !(inputWords.contains w) && check 18010 4 (w::inputWords))) = false
  have ht : inputWords.contains 18010=false := by decide +kernel
  rw [ht]
  simp only [Bool.false_or]
  apply Bool.eq_false_of_not_eq_true
  intro hit
  obtain ⟨v,hv,ok⟩ := List.any_eq_true.mp hit
  have q : addMoves inputWords = [34952, 61166, 8738, 17476, 41120, 64250, 2570, 20560, 43520, 65450, 170, 21760, 49344, 64764, 3084, 12336, 52224, 65484, 204, 13056, 61440, 65520, 240, 3840] := by decide +kernel
  rw [q] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  have bad : check 18010 4 (v::inputWords)=false := by
    rcases hv with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst v; exact Value129164AIGRoot18010_12.no34952
    · subst v; exact Value129164AIGRoot18010_16.no61166
    · subst v; exact Value129164AIGRoot18010_4.no8738
    · subst v; exact Value129164AIGRoot18010_8.no17476
    · subst v; exact Value129164AIGRoot18010_12.no41120
    · subst v; exact Value129164AIGRoot18010_16.no64250
    · subst v; exact Value129164AIGRoot18010_0.no2570
    · subst v; exact Value129164AIGRoot18010_8.no20560
    · subst v; exact Value129164AIGRoot18010_12.no43520
    · subst v; exact Value129164AIGRoot18010_20.no65450
    · subst v; exact Value129164AIGRoot18010_0.no170
    · subst v; exact Value129164AIGRoot18010_8.no21760
    · subst v; exact Value129164AIGRoot18010_12.no49344
    · subst v; exact Value129164AIGRoot18010_20.no64764
    · subst v; exact Value129164AIGRoot18010_4.no3084
    · subst v; exact Value129164AIGRoot18010_4.no12336
    · subst v; exact Value129164AIGRoot18010_16.no52224
    · subst v; exact Value129164AIGRoot18010_20.no65484
    · subst v; exact Value129164AIGRoot18010_0.no204
    · subst v; exact Value129164AIGRoot18010_8.no13056
    · subst v; exact Value129164AIGRoot18010_16.no61440
    · subst v; exact Value129164AIGRoot18010_20.no65520
    · subst v; exact Value129164AIGRoot18010_0.no240
    · subst v; exact Value129164AIGRoot18010_4.no3840
  rw [bad] at ok
  simp at ok
end Value129164AIGCertified18010

namespace Value129164AIGRoot18006_0
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no170 : check 18006 4 (170::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no204 : check 18006 4 (204::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no240 : check 18006 4 (240::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no2570 : check 18006 4 (2570::inputWords) = false := by decide +kernel
end Value129164AIGRoot18006_0

namespace Value129164AIGRoot18006_4
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no3084 : check 18006 4 (3084::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no3840 : check 18006 4 (3840::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no8738 : check 18006 4 (8738::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no12336 : check 18006 4 (12336::inputWords) = false := by decide +kernel
end Value129164AIGRoot18006_4

namespace Value129164AIGRoot18006_8
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no13056 : check 18006 4 (13056::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no17476 : check 18006 4 (17476::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no20560 : check 18006 4 (20560::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no21760 : check 18006 4 (21760::inputWords) = false := by decide +kernel
end Value129164AIGRoot18006_8

namespace Value129164AIGRoot18006_12
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no34952 : check 18006 4 (34952::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no41120 : check 18006 4 (41120::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no43520 : check 18006 4 (43520::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no49344 : check 18006 4 (49344::inputWords) = false := by decide +kernel
end Value129164AIGRoot18006_12

namespace Value129164AIGRoot18006_16
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no52224 : check 18006 4 (52224::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no61166 : check 18006 4 (61166::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no61440 : check 18006 4 (61440::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no64250 : check 18006 4 (64250::inputWords) = false := by decide +kernel
end Value129164AIGRoot18006_16

namespace Value129164AIGRoot18006_20
open Value129164AIGEnum
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no64764 : check 18006 4 (64764::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no65450 : check 18006 4 (65450::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no65484 : check 18006 4 (65484::inputWords) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no65520 : check 18006 4 (65520::inputWords) = false := by decide +kernel
end Value129164AIGRoot18006_20

namespace Value129164AIGCertified18006
open Value129164AIGEnum
theorem checked : check 18006 5 inputWords=false := by
  change (inputWords.contains 18006 || (addMoves inputWords).any
    (fun w => w != 0 && !(inputWords.contains w) && check 18006 4 (w::inputWords))) = false
  have ht : inputWords.contains 18006=false := by decide +kernel
  rw [ht]
  simp only [Bool.false_or]
  apply Bool.eq_false_of_not_eq_true
  intro hit
  obtain ⟨v,hv,ok⟩ := List.any_eq_true.mp hit
  have q : addMoves inputWords = [34952, 61166, 8738, 17476, 41120, 64250, 2570, 20560, 43520, 65450, 170, 21760, 49344, 64764, 3084, 12336, 52224, 65484, 204, 13056, 61440, 65520, 240, 3840] := by decide +kernel
  rw [q] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  have bad : check 18006 4 (v::inputWords)=false := by
    rcases hv with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · subst v; exact Value129164AIGRoot18006_12.no34952
    · subst v; exact Value129164AIGRoot18006_16.no61166
    · subst v; exact Value129164AIGRoot18006_4.no8738
    · subst v; exact Value129164AIGRoot18006_8.no17476
    · subst v; exact Value129164AIGRoot18006_12.no41120
    · subst v; exact Value129164AIGRoot18006_16.no64250
    · subst v; exact Value129164AIGRoot18006_0.no2570
    · subst v; exact Value129164AIGRoot18006_8.no20560
    · subst v; exact Value129164AIGRoot18006_12.no43520
    · subst v; exact Value129164AIGRoot18006_20.no65450
    · subst v; exact Value129164AIGRoot18006_0.no170
    · subst v; exact Value129164AIGRoot18006_8.no21760
    · subst v; exact Value129164AIGRoot18006_12.no49344
    · subst v; exact Value129164AIGRoot18006_20.no64764
    · subst v; exact Value129164AIGRoot18006_4.no3084
    · subst v; exact Value129164AIGRoot18006_4.no12336
    · subst v; exact Value129164AIGRoot18006_16.no52224
    · subst v; exact Value129164AIGRoot18006_20.no65484
    · subst v; exact Value129164AIGRoot18006_0.no204
    · subst v; exact Value129164AIGRoot18006_8.no13056
    · subst v; exact Value129164AIGRoot18006_16.no61440
    · subst v; exact Value129164AIGRoot18006_20.no65520
    · subst v; exact Value129164AIGRoot18006_0.no240
    · subst v; exact Value129164AIGRoot18006_4.no3840
  rw [bad] at ok
  simp at ok
end Value129164AIGCertified18006

namespace Value129164Exact11
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Value127626Lower9 Value129164AIGConnect

theorem cof25 : infSize (F 4 47525) 8 := by
  intro n h
  obtain ⟨C,hF,hn,hv⟩ := h
  have bin := atLeastBinary6 47525 18010 (by decide +kernel) (by decide) (by decide)
    (by decide) Value129164AIGCertified18010.checked C hF hv
  have nota := Value129164CofNotCount.T47525.atLeastTwoNots C hF hv
  have e := Value127626AIGFinish.counts C.gates
  change Value127626AIGCompiler.cost C.gates + PEqualNP.NotBracket.notCount C = C.size at e
  omega

theorem cof29 : infSize (F 4 47529) 8 := by
  intro n h
  obtain ⟨C,hF,hn,hv⟩ := h
  have bin := atLeastBinary6 47529 18006 (by decide +kernel) (by decide) (by decide)
    (by decide) Value129164AIGCertified18006.checked C hF hv
  have nota := Value129164CofNotCount.T47529.atLeastTwoNots C hF hv
  have e := Value127626AIGFinish.counts C.gates
  change Value127626AIGCompiler.cost C.gates + PEqualNP.NotBracket.notCount C = C.size at e
  omega

end Value129164Exact11


end PEqualNP.Outside.V_meta_129164__k11_aux

open PEqualNP.Outside.V_meta_129164__k11_aux

theorem PEqualNP.Outside.V_meta_129164__k11 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (16129585749276740727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => (16129585749276740727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  Value129164Lower11Bridge.exact_of_cofactors Value129164Exact11.cof25 Value129164Exact11.cof29
