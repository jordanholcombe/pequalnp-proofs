import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_112934__k11

namespace PrivateBase4.B6015
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def goal : Nat := 1008
def sampleRows : Fin 10 → Nat := ![14,13,11,7,12,10,9,6,5,3]
def sample (r : Fin 10) (i : Fin 4) : Bool := (sampleRows r).testBit i.val
def sampleBase : List Nat := [846, 685, 411, 119]
def antitone4 (x : Fin 4 → Bool) : Bool := (6015 : Nat).testBit (tableIndex x)

theorem base_on_rows : ∀ r : Fin 10,
    sampleBase.map (fun z => z.testBit r.val) = List.ofFn (sample r) := by decide +kernel
theorem goal_on_rows : ∀ r : Fin 10,
    goal.testBit r.val = antitone4 (sample r) := by decide +kernel

def bwOp : GateOp → List Nat → Nat
  | .and, xs => xs.foldr (· &&& ·) 1023
  | .or, xs => xs.foldr (· ||| ·) 0
  | .not, xs => 1023 ^^^ xs.headD 0
  | _, _ => 0

def bwGate (w : List Nat) (g : Gate) : Nat :=
    bwOp g.op (g.inputs.map fun k => w.getD k 0)

def bwRun (w : List Nat) (gs : List Gate) : List Nat :=
    gs.foldl (fun l g => l ++ [bwGate l g]) w

def allowedOp (op : GateOp) : Prop := op = .and ∨ op = .or ∨ op = .not
def goodGate (g : Gate) : Prop := allowedOp g.op ∧ g.inputs.length ≤ 2

theorem bw_not_on_row (r : Fin 10) (a : Nat) :
    (1023 ^^^ a).testBit r.val = !(a.testBit r.val) := by
  rw [Nat.testBit_xor,show (1023 : Nat) = 2^10-1 by decide, Nat.testBit_two_pow_sub_one]
  simp [r.isLt]

theorem bw_op_correct (r : Fin 10) (xs : List Nat) (o : GateOp) (ho : allowedOp o) :
    (bwOp o xs).testBit r.val = o.eval (xs.map fun v => v.testBit r.val) := by
  rcases ho with rfl|rfl|rfl
  · induction xs with
    | nil =>
      change (1023 : Nat).testBit r.val = true
      rw [show (1023 : Nat) = 2^10-1 by decide,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true r.isLt
    | cons x xs ih =>
      change (x &&& (bwOp .and xs)).testBit r.val =
        (x.testBit r.val && GateOp.and.eval (xs.map fun v => v.testBit r.val))
      simp [Nat.testBit_and,ih]
  · induction xs with
    | nil => simp [bwOp,GateOp.eval]
    | cons x xs ih =>
      change (x ||| (bwOp .or xs)).testBit r.val =
        (x.testBit r.val || GateOp.or.eval (xs.map fun v => v.testBit r.val))
      simp [Nat.testBit_or,ih]
  · cases xs with
    | nil => simpa [bwOp,GateOp.eval,Nat.zero_testBit] using bw_not_on_row r 0
    | cons x xs => exact bw_not_on_row r x

theorem bw_gate_correct (r : Fin 10) (w : List Nat) (g : Gate) (ho : allowedOp g.op) :
    (bwGate w g).testBit r.val =
    g.op.eval (g.inputs.map fun j => (w.map (fun n => n.testBit r.val)).getD j false) := by
  rw [bwGate,bw_op_correct r _ _ ho,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  symm
  simpa only [Nat.zero_testBit,Function.comp_apply] using List.getD_map w 0 (fun n : Nat => n.testBit r.val) (n := i)

theorem bw_run_correct (r : Fin 10) (w : List Nat) (gs : List Gate)
    (h : ∀ g ∈ gs, allowedOp g.op) :
    (bwRun w gs).map (fun n => n.testBit r.val) =
      (Circuit.mk gs 0).wires (w.map fun n => n.testBit r.val) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (bwRun (w ++ [bwGate w g]) gs).map _ = _
    rw [ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu)),List.map_append,List.map_cons,List.map_nil,
        bw_gate_correct _ _ _ (h g List.mem_cons_self)]
    rfl

theorem bw_output_goal (c : Circuit) (h : FanInTwo c)
    (he : ∀ x : Fin 4 → Bool, c.eval (List.ofFn x) = antitone4 x) :
    (bwRun sampleBase c.gates).getD c.output 0 = goal := by
  have hi (r : Fin 10) :
      ((bwRun sampleBase c.gates).getD c.output 0).testBit r.val = goal.testBit r.val := by
    have hd : ((bwRun sampleBase c.gates).map (fun n => n.testBit r.val)).getD c.output false =
        ((bwRun sampleBase c.gates).getD c.output 0).testBit r.val :=
      by simpa only [Nat.zero_testBit] using List.getD_map (bwRun sampleBase c.gates) 0 (fun n : Nat => n.testBit r.val) (n := c.output)
    rw [← hd, bw_run_correct r sampleBase c.gates
      (fun g hg => by simpa [allowedOp] using (h g hg).1),base_on_rows,goal_on_rows]
    exact he (sample r)

  have hb (w : List Nat) (gs : List Gate) (hw : ∀ v ∈ w, v < 1024) :
      ∀ v ∈ bwRun w gs, v < 1024 := by
    have ro (o : GateOp) (xs : List Nat) (hx : ∀ z ∈ xs, z < 1024) : bwOp o xs < 1024 := by
      cases o
      · induction xs with
        | nil => decide
        | cons z zs ih => exact Nat.and_lt_two_pow (n := 10) _ (ih (fun v hv => hx v (List.mem_cons_of_mem _ hv)))
      · induction xs with
        | nil => decide
        | cons z zs ih => exact Nat.or_lt_two_pow (n := 10) (hx z List.mem_cons_self) (ih (fun v hv => hx v (List.mem_cons_of_mem _ hv)))
      · cases xs with
        | nil => decide
        | cons z zs => exact Nat.xor_lt_two_pow (n := 10) (by decide) (hx z List.mem_cons_self)
      · simp [bwOp]
      · simp [bwOp]
    induction gs generalizing w with
    | nil => exact hw
    | cons g gs ih =>
      apply ih
      intro v hv
      rcases List.mem_append.mp hv with h1|h2
      · exact hw v h1
      · have hf : v = bwGate w g := List.mem_singleton.mp h2
        subst v
        apply ro
        intro z hz
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
        by_cases ht : i < w.length
        · rw [List.getD_eq_getElem _ _ ht]
          exact hw _ (List.getElem_mem _)
        · rw [List.getD_eq_default _ _ (by omega)]
          decide
  have hb' : (bwRun sampleBase c.gates).getD c.output 0 < 1024 := by
    have hm := hb sampleBase c.gates (by intro v hv; simp [sampleBase] at hv; rcases hv with e|e|e|e <;> subst v <;> decide)
    by_cases ht : c.output < (bwRun sampleBase c.gates).length
    · rw [List.getD_eq_getElem _ _ ht]; exact hm _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; decide
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hx : i < 10
  · exact hi ⟨i,hx⟩
  · have hp : (2:Nat)^10 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb' hp),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show goal < 2^10 by decide) hp)]

inductive Made (s : List Nat) : Nat → Prop where
  | old {a} : a ∈ s → Made s a
  | invert {a} : a ∈ s → Made s (1023 ^^^ a)
  | meet {a b} : a ∈ s → b ∈ s → Made s (a &&& b)
  | join {a b} : a ∈ s → b ∈ s → Made s (a ||| b)

theorem Made.liftSubset {s t : List Nat} {x : Nat} (h : Made s x)
    (hsub : ∀ u ∈ s, u ∈ t) : Made t x := by
  cases h with
  | old h => exact .old (hsub _ h)
  | invert h => exact .invert (hsub _ h)
  | meet h1 h2 => exact .meet (hsub _ h1) (hsub _ h2)
  | join h1 h2 => exact .join (hsub _ h1) (hsub _ h2)

theorem madeBound {s : List Nat} {z : Nat} (h : Made s z)
    (hs : ∀ s0 ∈ s, s0 < 1024) : z < 1024 := by
  cases h with
  | old hh => exact hs _ hh
  | invert hh => exact Nat.xor_lt_two_pow (n:=10) (by decide) (hs _ hh)
  | meet ha hb => exact Nat.and_lt_two_pow (n:=10) _ (hs _ hb)
  | join ha hb => exact Nat.or_lt_two_pow (n:=10) (hs _ ha) (hs _ hb)

theorem op_made (s : List Nat) (o : GateOp) (l : List Nat)
    (h0 : 0 ∈ s) (h255 : 1023 ∈ s) (hs : ∀ v ∈ s, v < 1024)
    (ha : ∀ v ∈ l, v ∈ s) (hl : l.length ≤ 2) (ho : allowedOp o) :
    Made s (bwOp o l) := by
  have bound (u : Nat) (h : u ∈ l) : u &&& 1023 = u :=
    Nat.and_two_pow_sub_one_of_lt_two_pow (n := 10) (hs _ (ha _ h))
  cases l with
  | nil =>
    rcases ho with rfl|rfl|rfl
    · exact .old h255
    · exact .old h0
    · exact .invert h0
  | cons a as =>
    have as0 := ha a List.mem_cons_self
    cases as with
    | nil =>
      rcases ho with rfl|rfl|rfl
      · change Made s (a &&& 1023)
        rw [bound a List.mem_cons_self]
        exact .old as0
      · change Made s (a ||| 0)
        rw [Nat.or_zero]
        exact .old as0
      · exact .invert as0
    | cons b bs =>
      have hb : b ∈ a::b::bs := List.mem_cons_of_mem _ List.mem_cons_self
      have bs0 := ha b hb
      cases bs with
      | nil =>
        rcases ho with rfl|rfl|rfl
        · change Made s (a &&& (b &&& 1023))
          rw [bound b hb]
          exact .meet as0 bs0
        · change Made s (a ||| (b ||| 0))
          rw [Nat.or_zero]
          exact .join as0 bs0
        · exact .invert as0
      | cons d ds => simp at hl <;> omega

theorem gate_made (s w : List Nat) (g : Gate) (h0 : 0 ∈ s) (h255 : 1023 ∈ s)
    (hs : ∀ v ∈ s, v < 1024) (hw : ∀ v ∈ w, v ∈ s) (hg : goodGate g) :
    Made s (bwGate w g) := by
  apply op_made s g.op _ h0 h255 hs _ (by simpa using hg.2) hg.1
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  by_cases h : i < w.length
  · rw [List.getD_eq_getElem _ _ h]; exact hw _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0

theorem get_available {w s : List Nat} (h0 : 0 ∈ s) (h : ∀ v ∈ w, v ∈ s) (i : Nat) :
    w.getD i 0 ∈ s := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0

inductive Route : List Nat → Nat → Prop where
  | done {s} : goal ∈ s → Route s 0
  | go {s k z} : Made s z → Route (z::s) k → Route s (k+1)

theorem Route.liftAll {s : List Nat} {k : Nat} (r : Route s k) :
    ∀ t, (∀ a ∈ s, a ∈ t) → Route t k := by
  induction r with
  | done h =>
    intro t ht
    exact .done (ht _ h)
  | @go s k z hz r ih =>
    intro t ht
    apply Route.go (hz.liftSubset ht)
    apply ih
    intro u hu
    rcases List.mem_cons.mp hu with e|hh
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ht _ hh)

theorem bwRun_route (w s : List Nat) (gs : List Gate) (o : Nat)
    (h0 : 0 ∈ s) (h1 : 1023 ∈ s) (hb : ∀ v ∈ s, v < 1024)
    (hw : ∀ v ∈ w, v ∈ s) (hg : ∀ g ∈ gs, goodGate g)
    (he : (bwRun w gs).getD o 0 = goal) : Route s gs.length := by
  induction gs generalizing w s with
  | nil =>
    have ht : w.getD o 0 ∈ s := get_available h0 hw _
    change w.getD o 0 = goal at he
    rw [he] at ht
    exact .done ht
  | cons g gs ih =>
    let z := bwGate w g
    have hz : Made s z := gate_made s w g h0 h1 hb hw (hg g (by simp))
    apply Route.go hz
    apply ih (w++[z]) (z::s) (List.mem_cons_of_mem _ h0) (List.mem_cons_of_mem _ h1)
    · intro v hv
      rcases List.mem_cons.mp hv with e|hh
      · rw [e]; exact madeBound hz hb
      · exact hb _ hh
    · intro v hv
      rcases List.mem_append.mp hv with hf|hl
      · exact List.mem_cons_of_mem _ (hw _ hf)
      · rw [List.mem_singleton.mp hl]; exact List.mem_cons_self
    · intro h hh
      exact hg h (List.mem_cons_of_mem _ hh)
    · exact he
def splitKeys : Nat → Nat → Nat → List Nat
  | 0, bits, atPos => if bits.testBit 0 then [atPos] else []
  | level + 1, bits, atPos =>
    if bits == 0 then [] else
      let half := 2 ^ level
      splitKeys level (bits &&& (2 ^ half - 1)) atPos ++
      splitKeys level (bits >>> half) (atPos + half)

theorem splitKeys_sound (l bits off y : Nat) (hy : y ∈ splitKeys l bits off) :
    ∃ j < 2^l, off+j=y ∧ bits.testBit j = true := by
  induction l generalizing bits off y with
  | zero =>
    by_cases hb : bits.testBit 0 = true
    · have hEq : y = off := by simpa [splitKeys,hb] using hy
      exact ⟨0, by decide, by omega, hb⟩
    · simp [splitKeys,hb] at hy
  | succ l ih =>
    have hne : bits ≠ 0 := by
      intro h
      subst bits
      simp [splitKeys] at hy
    simp only [splitKeys, beq_iff_eq, if_neg hne, List.mem_append] at hy
    rw [pow_succ, Nat.mul_two]
    rcases hy with h | h
    · obtain ⟨j,hj,hEq,hBit⟩ := ih _ _ _ h
      refine ⟨j, by omega, hEq, ?_⟩
      simpa [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hj] using hBit
    · obtain ⟨j,hj,hEq,hBit⟩ := ih _ _ _ h
      refine ⟨j+2^l, by omega, by omega, ?_⟩
      simpa [Nat.testBit_shiftRight, Nat.add_comm] using hBit

theorem splitKeys_complete (level bits atPos j : ℕ) (hj : j < 2^level)
    (hbit : bits.testBit j = true) : atPos+j ∈ splitKeys level bits atPos := by
  induction level generalizing bits atPos j with
  | zero =>
    have h : j=0 := by simp at hj; omega
    subst j
    simp [splitKeys, hbit]
  | succ l ih =>
    have hne : bits ≠ 0 := by
      intro h
      subst bits
      simp at hbit
    simp only [splitKeys, beq_iff_eq, if_neg hne, List.mem_append]
    have hbound : j < 2^l + 2^l := by
      simpa [pow_succ, Nat.mul_two] using hj
    by_cases h : j < 2^l
    · left
      apply ih _ _ _ h
      simp [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hbit, h]
    · right
      have hle : 2^l ≤ j := by omega
      have hlt : j - 2^l < 2^l := by omega
      have he : atPos+j = (atPos+2^l)+(j-2^l) := by omega
      rw [he]
      apply ih _ _ _ hlt
      rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hle]
      exact hbit

def keys (s : Nat) : List Nat := splitKeys 10 s 0

theorem keys_spec {s v : Nat} : v ∈ keys s ↔ v < 1024 ∧ s.testBit v = true := by
  constructor
  · intro h
    obtain ⟨j,hj,he,hb⟩ := splitKeys_sound 10 s 0 v h
    simp at he
    subst v
    exact ⟨hj,hb⟩
  · rintro ⟨hj,hb⟩
    simpa [keys] using splitKeys_complete 10 s 0 v hj hb

def included (a b : Nat) : Bool := (a &&& b) == a

theorem included_bit {a b v : Nat} (h : included a b = true)
    (ha : a.testBit v = true) : b.testBit v = true := by
  have he : a &&& b = a := beq_iff_eq.mp h
  have hi := congrArg (fun n : Nat => n.testBit v) he
  simpa [Nat.testBit_and,ha] using hi

def gather (a : Nat) (s : List Nat) : Nat :=
  (s.filter (fun b => included a b)).foldl (· ||| ·) 0

namespace CoverImg

def wide : Nat := 2^1024-1

def columns : List Nat := [
  0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
  0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
  0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
  0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
  0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]

def col (i : Fin 10) := columns.getD i.val 0
def low (i : Fin 10) := wide ^^^ col i
def stride (i : Fin 10) := 2^i.val
def erase (i : Fin 10) := 1023 ^^^ stride i
def down (s : Nat) (i : Fin 10) : Nat :=
  (s &&& low i) ||| ((s &&& col i) >>> stride i)
def up (s : Nat) (i : Fin 10) : Nat :=
  (s &&& col i) ||| ((s &&& low i) <<< stride i)

def outputBitColumn (i : Nat) (ys : List Nat) : Nat :=
  ys.foldr (fun y rest => if y.testBit i then 2 ^ y ||| rest else rest) 0

theorem outputBitColumn_spec (i y : Nat) (ys : List Nat) :
    (outputBitColumn i ys).testBit y = (decide (y ∈ ys) && y.testBit i) := by
  induction ys with
  | nil => simp [outputBitColumn]
  | cons a ys ih =>
    change (if a.testBit i then 2^a ||| outputBitColumn i ys else outputBitColumn i ys).testBit y = _
    by_cases ha : a = y
    · subst a
      cases h : y.testBit i <;> simp [h,ih,Nat.testBit_or,Nat.testBit_two_pow]
    · cases h : a.testBit i <;> simp [h,ha,Ne.symm ha,ih,Nat.testBit_or,Nat.testBit_two_pow]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem col_eq_fold (i : Fin 10) : col i = outputBitColumn i.val (List.range 1024) := by
  fin_cases i <;> decide +kernel

theorem col_bit (i : Fin 10) (y : Fin 1024) : (col i).testBit y.val = y.val.testBit i.val := by
  rw [col_eq_fold, outputBitColumn_spec]
  simp [List.mem_range,y.isLt]

theorem low_bit (i : Fin 10) (y : Fin 1024) : (low i).testBit y.val = !y.val.testBit i.val := by
  rw [low,Nat.testBit_xor,col_bit]
  have h : wide.testBit y.val = true := by
    unfold wide
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true y.isLt
  simp [h]

theorem or_eq_sum_when_disjoint (a b : Nat) (hd : a &&& b = 0) : a ||| b = a + b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hp
    · simp
    · have hdiv : a / 2 &&& b / 2 = 0 := by rw [← Nat.and_div_two, hd]
      have hmod : a % 2 &&& b % 2 = 0 := by
        have h := Nat.and_mod_two_pow (a := a) (b := b) (n := 1)
        simpa [Nat.pow_one, hd] using h.symm
      have H := Nat.mod_add_div (a ||| b) 2
      rw [Nat.or_div_two, Nat.or_mod_two, ih hp (a := a/2) hdiv] at H
      have hA := Nat.mod_add_div a 2
      have hB := Nat.mod_add_div b 2
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        simp [ha,hb] at H hmod <;> omega

theorem erase_bits (i : Fin 10) (y j : Nat) (hy : y < 1024) :
    (y &&& erase i).testBit j = (y.testBit j && !(decide (i.val = j))) := by
  rw [Nat.testBit_and, erase, Nat.testBit_xor, stride, Nat.testBit_two_pow]
  have H : (1023 : Nat).testBit j = decide (j < 10) := by
    exact Nat.testBit_two_pow_sub_one 10 j
  rw [H]
  by_cases hJ : j < 10
  · simp [hJ]
  · have hp : 2^10 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hp)]
    rfl

theorem erase_index (i : Fin 10) (y : Fin 1024) :
    if y.val.testBit i.val then (y.val &&& erase i) + stride i = y.val
    else (y.val &&& erase i) = y.val := by
  have hd : (y.val &&& erase i) &&& stride i = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : i.val = j <;>
      simp [Nat.testBit_and, erase_bits i y.val j y.isLt, stride, Nat.testBit_two_pow, hj]
  cases h : y.val.testBit i.val
  · simp only [h, Bool.false_eq_true, if_false]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [erase_bits i y.val j y.isLt]
    by_cases hj : i.val = j
    · subst j
      simp [h]
    · simp [hj]
  · simp only [h, if_true]
    rw [← or_eq_sum_when_disjoint _ _ hd]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, erase_bits i y.val j y.isLt, stride, Nat.testBit_two_pow]
    by_cases hj : i.val = j
    · subst j
      simp [h]
    · simp [hj]

theorem put_index (i : Fin 10) (y : Fin 1024) :
    if y.val.testBit i.val then y.val ||| stride i = y.val
    else y.val ||| stride i = y.val + stride i := by
  cases h : y.val.testBit i.val
  · simp only [h, Bool.false_eq_true, if_false]
    apply or_eq_sum_when_disjoint
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, stride, Nat.testBit_two_pow]
    by_cases hj : i.val = j
    · subst j
      simp [h]
    · simp [hj]
  · simp only [h, if_true]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, stride, Nat.testBit_two_pow]
    by_cases hj : i.val = j
    · subst j
      simp [h]
    · simp [hj]

theorem down_hit (s y : Nat) (i : Fin 10) (hy : y < 1024) (h : s.testBit y = true) :
    (down s i).testBit (y &&& erase i) = true := by
  have hc : (col i).testBit y = y.testBit i.val := col_bit i ⟨y,hy⟩
  have hl : (low i).testBit y = !y.testBit i.val := low_bit i ⟨y,hy⟩
  have hi := erase_index i ⟨y,hy⟩
  change (if y.testBit i.val then (y &&& erase i) + stride i = y
    else (y &&& erase i) = y) at hi
  cases hb : y.testBit i.val
  · have e : y &&& erase i = y := by simpa [hb] using hi
    simp [down,e,Nat.testBit_or,Nat.testBit_and,hl,hb,h]
  · have e : stride i + (y &&& erase i) = y := by simpa [hb,Nat.add_comm] using hi
    simp [down,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_and,e,h,hc,hb]

theorem up_hit (s y : Nat) (i : Fin 10) (hy : y < 1024) (h : s.testBit y = true) :
    (up s i).testBit (y ||| stride i) = true := by
  have hc : (col i).testBit y = y.testBit i.val := col_bit i ⟨y,hy⟩
  have hl : (low i).testBit y = !y.testBit i.val := low_bit i ⟨y,hy⟩
  have hi := put_index i ⟨y,hy⟩
  change (if y.testBit i.val then y ||| stride i = y
    else y ||| stride i = y + stride i) at hi
  cases hb : y.testBit i.val
  · have e : y ||| stride i = y + stride i := by simpa [hb] using hi
    simp [up,e,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,hl,hb,h]
  · have e : y ||| stride i = y := by simpa [hb] using hi
    simp [up,e,Nat.testBit_or,Nat.testBit_and,hc,hb,h]

theorem erase_bound (i : Fin 10) : erase i < 2^10 := by
  fin_cases i <;> decide
theorem stride_bound (i : Fin 10) : stride i < 2^10 := by
  fin_cases i <;> decide

def andAt (x s : Nat) (i : Fin 10) := if x.testBit i.val then s else down s i
def orAt (x s : Nat) (i : Fin 10) := if x.testBit i.val then up s i else s

def maskAndAt (x s : Nat) (i : Fin 10) := if x.testBit i.val then s else s &&& erase i
def maskOrAt (x s : Nat) (i : Fin 10) := if x.testBit i.val then s ||| stride i else s

theorem and_fold (x y s : Nat) (l : List (Fin 10)) (hy : y < 1024) (h : s.testBit y = true) :
    (l.foldl (andAt x) s).testBit (l.foldl (maskAndAt x) y) = true := by
  induction l generalizing s y with
  | nil => exact h
  | cons i l ih =>
    simp only [List.foldl_cons,andAt,maskAndAt]
    cases hi : x.testBit i.val
    · simp only [Bool.false_eq_true,ite_false]
      exact ih _ _ (Nat.and_lt_two_pow _ (erase_bound i)) (down_hit s y i hy h)
    · simpa [hi] using ih y s hy h

theorem or_fold (x y s : Nat) (l : List (Fin 10)) (hy : y < 1024) (h : s.testBit y = true) :
    (l.foldl (orAt x) s).testBit (l.foldl (maskOrAt x) y) = true := by
  induction l generalizing s y with
  | nil => exact h
  | cons i l ih =>
    simp only [List.foldl_cons,orAt,maskOrAt]
    cases hi : x.testBit i.val
    · simpa [hi] using ih y s hy h
    · simp only [ite_true]
      exact ih _ _ (Nat.or_lt_two_pow hy (stride_bound i)) (up_hit s y i hy h)

theorem and_mask (x y m : Nat) (l : List (Fin 10)) :
    l.foldl (maskAndAt x) (y &&& m) = y &&& l.foldl (maskAndAt x) m := by
  induction l generalizing m with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons,maskAndAt]
    cases hi : x.testBit i.val
    · simp only [Bool.false_eq_true,ite_false,Nat.and_assoc]
      exact ih _
    · simpa [hi] using ih m

theorem or_mask (x y m : Nat) (l : List (Fin 10)) :
    l.foldl (maskOrAt x) (y ||| m) = y ||| l.foldl (maskOrAt x) m := by
  induction l generalizing m with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons,maskOrAt]
    cases hi : x.testBit i.val
    · simpa [hi] using ih m
    · simp only [ite_true,Nat.or_assoc]
      exact ih _

def idx := List.finRange 10

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem and_id : ∀ x : Fin 1024, idx.foldl (maskAndAt x.val) 1023 = x.val := by decide +kernel
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem or_id : ∀ x : Fin 1024, idx.foldl (maskOrAt x.val) 0 = x.val := by decide +kernel

def meets (a x : Nat) := idx.foldl (andAt x) a
def joins (a x : Nat) := idx.foldl (orAt x) a

theorem meet_hit {a x y : Nat} (hx : x < 1024) (hy : y < 1024) (h : a.testBit y = true) :
    (meets a x).testBit (x &&& y) = true := by
  have hh := and_fold x y a idx hy h
  have e : y &&& 1023 = y := by
    rw [show (1023 : Nat) = 2^10-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hy]
  rw [← e, and_mask, and_id ⟨x,hx⟩] at hh
  simpa only [meets, joins, Nat.and_comm, Nat.or_comm] using hh

theorem join_hit {a x y : Nat} (hx : x < 1024) (hy : y < 1024) (h : a.testBit y = true) :
    (joins a x).testBit (x ||| y) = true := by
  have hh := or_fold x y a idx hy h
  have e : y ||| 0 = y := by simp
  rw [← e, or_mask, or_id ⟨x,hx⟩] at hh
  simpa only [meets, joins, Nat.and_comm, Nat.or_comm] using hh

end CoverImg

def covered (a : Nat) (s : List Nat) : Bool :=
  let b := gather a s
  included a b &&
    (keys a).all (fun x => b.testBit (1023 ^^^ x) && included (CoverImg.meets a x ||| CoverImg.joins a x) b)

theorem made_in_gather {a z : Nat} {bs : List Nat} (h : covered a bs = true)
    (hz : Made (keys a) z) : (gather a bs).testBit z = true := by
  have hh : included a (gather a bs) = true ∧
      (keys a).all (fun x => (gather a bs).testBit (1023 ^^^ x) && included (CoverImg.meets a x ||| CoverImg.joins a x) (gather a bs)) = true :=
    Bool.and_eq_true_iff.mp h
  cases hz with
  | old h => exact included_bit hh.1 (keys_spec.mp h).2
  | @invert x hx => exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2 x hx)).1
  | @meet x y hx hy =>
    apply included_bit (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2 x hx)).2
    have h' := CoverImg.meet_hit (keys_spec.mp hx).1 (keys_spec.mp hy).1 (keys_spec.mp hy).2
    simp [h']
  | @join x y hx hy =>
    apply included_bit (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2 x hx)).2
    have h' := CoverImg.join_hit (keys_spec.mp hx).1 (keys_spec.mp hy).1 (keys_spec.mp hy).2
    simp [h']

theorem fold_or_origin (s : List Nat) (z a : Nat)
    (h : (s.foldl (· ||| ·) a).testBit z = true) :
    a.testBit z = true ∨ ∃ b ∈ s, b.testBit z = true := by
  induction s generalizing a with
  | nil => exact Or.inl h
  | cons q s ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with hA | ⟨b,hb,hB⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at hA
      exact hA.elim Or.inl (fun hb => Or.inr ⟨q,List.mem_cons_self,hb⟩)
    · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,hB⟩

theorem cover_step {a z : Nat} {bs : List Nat} (h : covered a bs = true)
    (hz : Made (keys a) z) :
    ∃ b ∈ bs, ∀ u ∈ z :: keys a, u ∈ keys b := by
  have hBit := made_in_gather h hz
  unfold gather at hBit
  rcases fold_or_origin _ _ _ hBit with h0 | ⟨b,hb,hB⟩
  · simp at h0
  · rw [List.mem_filter] at hb
    refine ⟨b,hb.1,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact keys_spec.mpr ⟨madeBound hz (fun _ h => (keys_spec.mp h).1),hB⟩
    · obtain ⟨hl, ht⟩ := keys_spec.mp hu
      exact keys_spec.mpr ⟨hl,included_bit hb.2 ht⟩

theorem Route.pad {s : List Nat} {n : Nat} (h : Route s n) (hz : 0 ∈ s) (j : Nat) :
    Route s (n+j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact Route.go (Made.old hz) (ih.liftAll _ (fun u hu => List.mem_cons_of_mem _ hu))

def sparsePacked : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => (1 <<< (w &&& 1023)) ||| sparsePacked n (w >>> 10)

def common0 : Nat := (sparsePacked 6 1152726527481338880)
def anchor0_0 : Nat := (sparsePacked 6 1152726527481338880)
def chunk0_0 : List Nat := [anchor0_0]
def layer0 : List Nat := chunk0_0

def common1 : Nat := (sparsePacked 6 1152726527481338880)
def anchor1_0 : Nat := (sparsePacked 7 1180573411341776313344)
def chunk1_0 : List Nat := [anchor1_0, (common1 ||| (sparsePacked 1 991)), (common1 ||| (sparsePacked 1 959)), (common1 ||| (sparsePacked 1 904)), (common1 ||| (sparsePacked 1 895)), (common1 ||| (sparsePacked 1 767)), (common1 ||| (sparsePacked 1 612)), (common1 ||| (sparsePacked 1 524))]
def anchor1_1 : Nat := (sparsePacked 7 1180391964248571501568)
def chunk1_1 : List Nat := [anchor1_1, (common1 ||| (sparsePacked 1 338)), (common1 ||| (sparsePacked 1 266)), (common1 ||| (sparsePacked 1 177)), (common1 ||| (sparsePacked 1 137)), (common1 ||| (sparsePacked 1 70)), (common1 ||| 0x2000000000), (common1 ||| 0x80000)]
def layer1 : List Nat := chunk1_0 ++ chunk1_1

def common2 : Nat := (sparsePacked 6 1152726527481338880)
def anchor2_0 : Nat := (sparsePacked 9 1237921112726304072397872128)
def chunk2_0 : List Nat := [anchor2_0, (common2 ||| (sparsePacked 2 1032127)), (common2 ||| (sparsePacked 4 1065084681740)), (common2 ||| (sparsePacked 7 1162089597469069025672)), (common2 ||| (sparsePacked 2 1015688)), (common2 ||| (sparsePacked 2 982920)), (common2 ||| (sparsePacked 2 964488)), (common2 ||| (sparsePacked 2 1032063))]
def anchor2_1 : Nat := (sparsePacked 8 1208888781816316554238976)
def chunk2_1 : List Nat := [anchor2_1, (common2 ||| (sparsePacked 2 982911)), (common2 ||| (sparsePacked 2 926591)), (common2 ||| (sparsePacked 2 982798)), (common2 ||| (sparsePacked 2 1031935)), (common2 ||| (sparsePacked 2 1015551)), (common2 ||| (sparsePacked 4 1030523386899)), (common2 ||| (sparsePacked 2 926463))]
def anchor2_2 : Nat := (sparsePacked 10 1267495648463072979883769584640)
def chunk2_2 : List Nat := [anchor2_2, (common2 ||| (sparsePacked 2 1015437)), (common2 ||| (sparsePacked 3 1056543300)), (common2 ||| (sparsePacked 2 1015396)), (common2 ||| (sparsePacked 2 982628)), (common2 ||| (sparsePacked 5 994901899120740)), (common2 ||| (sparsePacked 2 917092)), (common2 ||| (sparsePacked 2 786020))]
def anchor2_3 : Nat := (sparsePacked 8 1208721443639662407179264)
def chunk2_3 : List Nat := [anchor2_3, (common2 ||| (sparsePacked 2 646756)), (common2 ||| (sparsePacked 2 785998)), (common2 ||| (sparsePacked 2 917037)), (common2 ||| (sparsePacked 2 1031692)), (common2 ||| (sparsePacked 2 926220)), (common2 ||| (sparsePacked 2 627212)), (common2 ||| (sparsePacked 2 1031679))]
def anchor2_4 : Nat := (sparsePacked 10 1267611705247020338279489804288)
def chunk2_4 : List Nat := [anchor2_4, (common2 ||| (sparsePacked 4 1030254689317)), (common2 ||| (sparsePacked 2 926207)), (common2 ||| (sparsePacked 2 916991)), (common2 ||| (sparsePacked 4 824096062601)), (common2 ||| (sparsePacked 2 627199)), (common2 ||| (sparsePacked 2 537087)), (common2 ||| (sparsePacked 2 524799))]
def anchor2_5 : Nat := (sparsePacked 8 1208721371404925664353280)
def chunk2_5 : List Nat := [anchor2_5, (common2 ||| (sparsePacked 2 1031563)), (common2 ||| (sparsePacked 3 1056262466)), (common2 ||| (sparsePacked 3 1039485202)), (common2 ||| (sparsePacked 2 982354)), (common2 ||| (sparsePacked 2 926034)), (common2 ||| (sparsePacked 2 916818)), (common2 ||| (sparsePacked 3 904218706))]
def anchor2_6 : Nat := (sparsePacked 8 1208721463905644831693824)
def chunk2_6 : List Nat := [anchor2_6, (common2 ||| (sparsePacked 2 627026)), (common2 ||| (sparsePacked 2 536914)), (common2 ||| (sparsePacked 2 523602)), (common2 ||| (sparsePacked 2 486738)), (common2 ||| (sparsePacked 2 384338)), (common2 ||| (sparsePacked 2 523598)), (common2 ||| (sparsePacked 2 916763))]
def anchor2_7 : Nat := (sparsePacked 8 1208907173213979099126784)
def chunk2_7 : List Nat := [anchor2_7, (common2 ||| (sparsePacked 2 1015050)), (common2 ||| (sparsePacked 3 1006550282)), (common2 ||| (sparsePacked 2 925962)), (common2 ||| (sparsePacked 2 916746)), (common2 ||| (sparsePacked 2 785674)), (common2 ||| (sparsePacked 2 775434)), (common2 ||| (sparsePacked 2 626954))]
def anchor2_8 : Nat := (sparsePacked 8 1208721371404831023029248)
def chunk2_8 : List Nat := [anchor2_8, (common2 ||| (sparsePacked 2 523530)), (common2 ||| (sparsePacked 2 392458)), (common2 ||| (sparsePacked 2 346378)), (common2 ||| (sparsePacked 2 785664)), (common2 ||| (sparsePacked 4 1081517196337)), (common2 ||| (sparsePacked 3 1039320209)), (common2 ||| (sparsePacked 3 1005765793))]
def anchor2_9 : Nat := (sparsePacked 8 1208788422299004500564992)
def chunk2_9 : List Nat := [anchor2_9, (common2 ||| (sparsePacked 2 916657)), (common2 ||| (sparsePacked 2 785585)), (common2 ||| (sparsePacked 2 718001)), (common2 ||| (sparsePacked 2 626865)), (common2 ||| (sparsePacked 2 536753)), (common2 ||| (sparsePacked 2 523441)), (common2 ||| (sparsePacked 2 453809))]
def anchor2_10 : Nat := (sparsePacked 8 1208721371280507732614144)
def chunk2_10 : List Nat := [anchor2_10, (common2 ||| (sparsePacked 2 272561)), (common2 ||| (sparsePacked 2 523437)), (common2 ||| (sparsePacked 2 785563)), (common2 ||| (sparsePacked 2 998537)), (common2 ||| (sparsePacked 2 982153)), (common2 ||| (sparsePacked 2 925833)), (common2 ||| (sparsePacked 2 916617))]
def anchor2_11 : Nat := (sparsePacked 8 1208767669711921535376384)
def chunk2_11 : List Nat := [anchor2_11, (common2 ||| (sparsePacked 2 626825)), (common2 ||| (sparsePacked 2 536713)), (common2 ||| (sparsePacked 2 346249)), (common2 ||| (sparsePacked 2 272521)), (common2 ||| (sparsePacked 2 181385)), (common2 ||| (sparsePacked 2 916608)), (common2 ||| (sparsePacked 2 1031271))]
def anchor2_12 : Nat := (sparsePacked 8 1208888726469905235401728)
def chunk2_12 : List Nat := [anchor2_12, (common2 ||| (sparsePacked 2 1031238)), (common2 ||| (sparsePacked 2 982086)), (common2 ||| (sparsePacked 2 975942)), (common2 ||| (sparsePacked 2 925766)), (common2 ||| (sparsePacked 2 916550)), (common2 ||| (sparsePacked 3 805026886)), (common2 ||| (sparsePacked 2 626758))]
def anchor2_13 : Nat := (sparsePacked 8 1208721371404830868838400)
def chunk2_13 : List Nat := [anchor2_13, (common2 ||| (sparsePacked 2 346182)), (common2 ||| (sparsePacked 2 272454)), (common2 ||| (sparsePacked 2 181318)), (common2 ||| (sparsePacked 2 140358)), (common2 ||| (sparsePacked 2 982080)), (common2 ||| (sparsePacked 2 982071)), (common2 ||| (sparsePacked 4 1082197392421))]
def anchor2_14 : Nat := (sparsePacked 8 1208888726469905235350528)
def chunk2_14 : List Nat := [anchor2_14, (common2 ||| (sparsePacked 2 1009701)), (common2 ||| (sparsePacked 2 925733)), (common2 ||| (sparsePacked 2 785445)), (common2 ||| (sparsePacked 2 626725)), (common2 ||| (sparsePacked 2 536613)), (common2 ||| (sparsePacked 2 346149)), (common2 ||| (sparsePacked 2 272421))]
def anchor2_15 : Nat := (sparsePacked 8 1208721371280334799279104)
def chunk2_15 : List Nat := [anchor2_15, (common2 ||| (sparsePacked 2 140325)), (common2 ||| 0x400000002000000000), (common2 ||| (sparsePacked 2 1014816)), (common2 ||| (sparsePacked 2 1031187)), (common2 ||| (sparsePacked 2 1028115)), (common2 ||| (sparsePacked 4 1065017506835)), (common2 ||| (sparsePacked 2 925715))]
def anchor2_16 : Nat := (sparsePacked 8 1208721371501587892030464)
def chunk2_16 : List Nat := [anchor2_16, (common2 ||| (sparsePacked 2 536595)), (common2 ||| (sparsePacked 2 523283)), (common2 ||| (sparsePacked 2 346131)), (common2 ||| (sparsePacked 2 272403)), (common2 ||| (sparsePacked 2 181267)), (common2 ||| (sparsePacked 2 140307)), (common2 ||| 0x400000000000080000)]
def anchor2_17 : Nat := (sparsePacked 8 1208721371280272436251648)
def chunk2_17 : List Nat := [anchor2_17, (common2 ||| (sparsePacked 2 1031184)), (common2 ||| (sparsePacked 2 536584)), (common2 ||| (sparsePacked 2 272392)), (common2 ||| (sparsePacked 2 140296)), (common2 ||| (sparsePacked 2 536580)), (common2 ||| 0x400000000000000010), (anchor2_17 ^^^ 0x80010)]
def anchor2_18 : Nat := (sparsePacked 8 1208721371280430362265600)
def chunk2_18 : List Nat := [anchor2_18, (common2 ||| 0x400000000000000004), (common2 ||| 0x80004), (common2 ||| (sparsePacked 2 140289)), (common2 ||| 0x2000000002), (common2 ||| 0x80002)]
def layer2 : List Nat := chunk2_0 ++ chunk2_1 ++ chunk2_2 ++ chunk2_3 ++ chunk2_4 ++ chunk2_5 ++ chunk2_6 ++ chunk2_7 ++ chunk2_8 ++ chunk2_9 ++ chunk2_10 ++ chunk2_11 ++ chunk2_12 ++ chunk2_13 ++ chunk2_14 ++ chunk2_15 ++ chunk2_16 ++ chunk2_17 ++ chunk2_18

def common3 : Nat := (sparsePacked 6 1152726527481338880)
def anchor3_0 : Nat := (sparsePacked 9 1237799344526805918525021184)
def chunk3_0 : List Nat := [anchor3_0, (common3 ||| (sparsePacked 8 1189979747808326682410376)), (anchor3_0 ^^^ (sparsePacked 14 1371953241296267434237252053893126116483121)), (common3 ||| (sparsePacked 3 1006501695)), (common3 ||| (sparsePacked 4 1030708017418)), (common3 ||| (sparsePacked 15 1404880166986352028100177202644844434990440695)), (common3 ||| (sparsePacked 3 1040137869)), (common3 ||| (sparsePacked 3 1040065165))]
def anchor3_1 : Nat := (sparsePacked 11 1297915544004936051899138064899072)
def chunk3_1 : List Nat := [anchor3_1, (common3 ||| (sparsePacked 7 1043230253772822430820)), (anchor3_1 ^^^ (sparsePacked 10 1244030509438133060658895530084)), (common3 ||| (sparsePacked 21 1619766821817350870281247045352170180941863161520629927330779172)), (common3 ||| (sparsePacked 10 1247766047689322548341286408292)), (common3 ||| (sparsePacked 3 1006385764)), (common3 ||| (sparsePacked 3 786010386)), (common3 ||| (sparsePacked 3 1039808100))]
def anchor3_2 : Nat := (sparsePacked 13 1360974812823428377517823413309580349440)
def chunk3_2 : List Nat := [anchor3_2, (common3 ||| (sparsePacked 7 1162072537109181581634)), (common3 ||| (sparsePacked 3 948698702)), (common3 ||| (sparsePacked 3 804885070)), (common3 ||| (sparsePacked 3 1006501421)), (common3 ||| (sparsePacked 3 948829741)), (common3 ||| (sparsePacked 3 939102765)), (common3 ||| (sparsePacked 6 1134871852905013772))]
def anchor3_3 : Nat := (sparsePacked 10 1267551327616169926841806740480)
def chunk3_3 : List Nat := [anchor3_3, (common3 ||| (sparsePacked 5 1090646714482188)), (common3 ||| (sparsePacked 3 948449288)), (common3 ||| (sparsePacked 5 1090646714366476)), (common3 ||| (sparsePacked 5 1090646714351116)), (common3 ||| (sparsePacked 5 1090646714234380)), (common3 ||| (sparsePacked 5 1108170013015564)), (common3 ||| (sparsePacked 7 1143625969285130223116))]
def anchor3_4 : Nat := (sparsePacked 11 1297926744817266790458298152901632)
def chunk3_4 : List Nat := [anchor3_4, (common3 ||| (sparsePacked 6 864389440930853130)), (common3 ||| (sparsePacked 7 1143625969147548635660)), (common3 ||| (sparsePacked 10 1247699525776253573389414305892)), (common3 ||| (sparsePacked 4 824202311936)), (anchor3_4 ^^^ (sparsePacked 2 926308)), (anchor3_4 ^^^ (sparsePacked 3 1040065102)), (anchor3_4 ^^^ (sparsePacked 2 926253))]
def anchor3_5 : Nat := (sparsePacked 15 1427111421392614453091665874797991290219892736)
def chunk3_5 : List Nat := [anchor3_5, (common3 ||| (sparsePacked 3 939046399)), (common3 ||| (sparsePacked 6 1116822235240725508)), (common3 ||| (sparsePacked 5 984887137415679)), (common3 ||| (sparsePacked 3 642265096)), (common3 ||| (sparsePacked 4 1064614460486)), (common3 ||| (sparsePacked 4 563178110125)), (common3 ||| (sparsePacked 3 1056453107))]
def anchor3_6 : Nat := (sparsePacked 9 1237730684318657169232878592)
def chunk3_6 : List Nat := [anchor3_6, (anchor3_6 ^^^ (sparsePacked 4 1065084681727)), (anchor3_6 ^^^ (sparsePacked 2 926207)), (anchor3_6 ^^^ (sparsePacked 10 1108884336251819678631811206214)), (anchor3_6 ^^^ (sparsePacked 2 627199)), (common3 ||| (sparsePacked 9 1218445572565066959236180290)), (common3 ||| (sparsePacked 4 824179082506)), (common3 ||| (sparsePacked 5 1108273310084233))]
def anchor3_7 : Nat := (sparsePacked 16 1461479269757286943819379639473158065819733842944)
def chunk3_7 : List Nat := [anchor3_7, (common3 ||| (sparsePacked 5 1107883161358731)), (common3 ||| (sparsePacked 3 1056453003)), (common3 ||| (sparsePacked 10 1206914070094414927216976855168)), (common3 ||| (sparsePacked 5 1090317564856594)), (common3 ||| (sparsePacked 4 1030622627922)), (anchor3_7 ^^^ (sparsePacked 12 1222638545412937744275000320942416130)), (common3 ||| (sparsePacked 5 1090587490339090))]
def anchor3_8 : Nat := (sparsePacked 9 1237896219998098106175577088)
def chunk3_8 : List Nat := [anchor3_8, (anchor3_8 ^^^ (sparsePacked 3 1034878463)), (common3 ||| (sparsePacked 3 1006501202)), (common3 ||| (sparsePacked 5 994920190303570)), (common3 ||| (sparsePacked 3 1006385490)), (common3 ||| (sparsePacked 3 642252114)), (common3 ||| (sparsePacked 4 1064720222482)), (common3 ||| (sparsePacked 10 1247766093425409846790246902018))]
def anchor3_9 : Nat := (sparsePacked 18 1532471986794896251090357837557630186878730359525165056)
def chunk3_9 : List Nat := [anchor3_9, (common3 ||| (sparsePacked 4 961661210962)), (common3 ||| (sparsePacked 8 1046998683756020577215570)), (common3 ||| (sparsePacked 3 786010450)), (common3 ||| (sparsePacked 4 1081807817026)), (common3 ||| (sparsePacked 10 1227959033805920770393718933522)), (common3 ||| (sparsePacked 3 948449618)), (common3 ||| (sparsePacked 9 1083007163542972248304470034))]
def anchor3_10 : Nat := (sparsePacked 9 1237730684417750560120364032)
def chunk3_10 : List Nat := [anchor3_10, (common3 ||| (sparsePacked 3 549977426)), (common3 ||| (sparsePacked 15 1404903327351881227640299141398307104821954626)), (common3 ||| (sparsePacked 3 549965138)), (common3 ||| (sparsePacked 4 1081672550722)), (common3 ||| (sparsePacked 3 536164525)), (common3 ||| (sparsePacked 3 938999118)), (common3 ||| (sparsePacked 6 1060466594946562314))]
def anchor3_11 : Nat := (sparsePacked 10 1267436225650291689566174829568)
def chunk3_11 : List Nat := [anchor3_11, (common3 ||| (sparsePacked 3 642252110)), (common3 ||| (sparsePacked 4 563176930638)), (common3 ||| (sparsePacked 3 537394510)), (common3 ||| (sparsePacked 3 536168782)), (common3 ||| (sparsePacked 3 1006501147)), (common3 ||| (sparsePacked 3 948829467)), (common3 ||| (sparsePacked 4 961775505691))]
def anchor3_12 : Nat := (sparsePacked 9 1237788719109754932002151424)
def chunk3_12 : List Nat := [anchor3_12, (common3 ||| (sparsePacked 3 938999067)), (common3 ||| (sparsePacked 3 938867995)), (common3 ||| (sparsePacked 3 938821915)), (common3 ||| (sparsePacked 4 925920159826)), (common3 ||| (sparsePacked 4 1065084697866)), (common3 ||| (sparsePacked 6 1080775821325772864)), (common3 ||| (sparsePacked 4 1030708133130))]
def anchor3_13 : Nat := (sparsePacked 10 1267573134324088698852199226368)
def chunk3_13 : List Nat := [anchor3_13, (common3 ||| (sparsePacked 4 1064872192177)), (anchor3_13 ^^^ (sparsePacked 10 1247688514565546462300615099509)), (common3 ||| (sparsePacked 4 971456904458)), (common3 ||| (sparsePacked 4 824354023432)), (common3 ||| (sparsePacked 3 1039807754)), (common3 ||| (sparsePacked 9 1218559309878316340789651556)), (common3 ||| (sparsePacked 3 794398986))]
def anchor3_14 : Nat := (sparsePacked 9 1237788719109754931984325632)
def chunk3_14 : List Nat := [anchor3_14, (common3 ||| (sparsePacked 4 1030707753226)), (common3 ||| (sparsePacked 5 1090646714102026)), (common3 ||| (sparsePacked 13 1339798087207113435811336986613434820872)), (common3 ||| (sparsePacked 3 794308874)), (common3 ||| (sparsePacked 5 984887137415434)), (common3 ||| (sparsePacked 3 642252042)), (common3 ||| (sparsePacked 3 537394442))]
def anchor3_15 : Nat := (sparsePacked 9 1237730684318643880452021248)
def chunk3_15 : List Nat := [anchor3_15, (common3 ||| (sparsePacked 10 1247766093751727218914960333952)), (common3 ||| (sparsePacked 3 1039531274)), (common3 ||| (sparsePacked 3 948305162)), (common3 ||| (sparsePacked 3 804650250)), (common3 ||| (sparsePacked 3 794164490)), (common3 ||| (sparsePacked 3 671481098)), (common3 ||| (sparsePacked 3 642120970))]
def anchor3_16 : Nat := (sparsePacked 9 1237730684318547093364005888)
def chunk3_16 : List Nat := [anchor3_16, (common3 ||| (sparsePacked 8 1170999025266743495117066)), (common3 ||| (sparsePacked 3 948259082)), (common3 ||| (sparsePacked 4 813177251842)), (common3 ||| (sparsePacked 3 549800202)), (common3 ||| (sparsePacked 5 948328059906130)), (common3 ||| (sparsePacked 5 1054843248846912)), (common3 ||| (sparsePacked 3 401946890))]
def anchor3_17 : Nat := (sparsePacked 9 1237730684191289510191029248)
def chunk3_17 : List Nat := [anchor3_17, (common3 ||| (sparsePacked 3 1039924480)), (common3 ||| (sparsePacked 4 971467213056)), (common3 ||| (sparsePacked 3 804530432)), (common3 ||| (sparsePacked 6 1080598304675513505)), (common3 ||| (sparsePacked 8 1189999387782532281025585)), (common3 ||| (sparsePacked 11 1277731046718016406565726997323953)), (common3 ||| (sparsePacked 12 1308418164159393170876665807554790417))]
def anchor3_18 : Nat := (sparsePacked 10 1267565834726005213223841815552)
def chunk3_18 : List Nat := [anchor3_18, (common3 ||| (sparsePacked 5 1108254292886577)), (common3 ||| (sparsePacked 4 1064763049105)), (common3 ||| (sparsePacked 6 1134454730336158769)), (common3 ||| (sparsePacked 4 1064720057489)), (common3 ||| (sparsePacked 7 1106660247413343831201)), (common3 ||| (sparsePacked 6 1018779544699716708)), (common3 ||| (sparsePacked 5 833135197130929))]
def anchor3_19 : Nat := (sparsePacked 13 1361108536017518330717385872859720631296)
def chunk3_19 : List Nat := [anchor3_19, (common3 ||| (sparsePacked 11 1257430051055727446176281739314321)), (common3 ||| (sparsePacked 3 948449457)), (common3 ||| (sparsePacked 8 1133220093283071103780001)), (common3 ||| (sparsePacked 3 642265265)), (common3 ||| (sparsePacked 3 642251953)), (common3 ||| (sparsePacked 4 563176991921)), (common3 ||| (sparsePacked 3 537394353))]
def anchor3_20 : Nat := (sparsePacked 9 1237730684318643880358697984)
def chunk3_20 : List Nat := [anchor3_20, (common3 ||| (sparsePacked 4 657738624177)), (common3 ||| (sparsePacked 6 1134853654414804017)), (common3 ||| (sparsePacked 10 1247453637773674105349480813617)), (common3 ||| (sparsePacked 5 1089979235353745)), (common3 ||| (sparsePacked 4 1030073009313)), (common3 ||| (sparsePacked 7 1043212409572817011794)), (common3 ||| (sparsePacked 4 961463797937))]
def anchor3_21 : Nat := (sparsePacked 9 1237730684417626236754451456)
def chunk3_21 : List Nat := [anchor3_21, (common3 ||| (sparsePacked 3 549800113)), (common3 ||| (sparsePacked 3 536168625)), (common3 ||| (sparsePacked 3 523585713)), (common3 ||| (sparsePacked 3 938765489)), (common3 ||| (sparsePacked 7 1106714290331484079265)), (common3 ||| (sparsePacked 7 1162010753003662001201)), (common3 ||| (sparsePacked 3 642001073))]
def anchor3_22 : Nat := (sparsePacked 9 1237730684303910268853935104)
def chunk3_22 : List Nat := [anchor3_22, (common3 ||| (sparsePacked 3 401877169)), (common3 ||| (sparsePacked 3 354691249)), (common3 ||| (sparsePacked 3 804520113)), (common3 ||| (sparsePacked 3 642251949)), (common3 ||| (sparsePacked 3 948436141)), (common3 ||| (sparsePacked 3 938998957)), (common3 ||| (sparsePacked 4 913216719021))]
def anchor3_23 : Nat := (sparsePacked 9 1237730684303910268849740800)
def chunk3_23 : List Nat := [anchor3_23, (common3 ||| (sparsePacked 3 536003757)), (common3 ||| (sparsePacked 3 549964961)), (common3 ||| (sparsePacked 3 1039924379)), (common3 ||| (sparsePacked 3 948698267)), (common3 ||| (sparsePacked 4 932812787867)), (common3 ||| (sparsePacked 4 824178901147)), (common3 ||| (sparsePacked 3 804604059))]
def anchor3_24 : Nat := (sparsePacked 9 1237730779039380230382935040)
def chunk3_24 : List Nat := [anchor3_24, (common3 ||| (sparsePacked 3 804439195)), (common3 ||| (sparsePacked 5 1108273310661769)), (common3 ||| (sparsePacked 5 1108273310605449)), (common3 ||| (sparsePacked 3 1006510217)), (common3 ||| (sparsePacked 3 1006501001)), (common3 ||| (sparsePacked 3 1023278217)), (common3 ||| (sparsePacked 4 1082298062985))]
def anchor3_25 : Nat := (sparsePacked 9 1237883212737683131517230080)
def chunk3_25 : List Nat := [anchor3_25, (anchor3_25 ^^^ (sparsePacked 2 999359)), (common3 ||| (sparsePacked 14 1371953241294998680167770215906480355419254)), (common3 ||| (sparsePacked 3 939382921)), (common3 ||| (sparsePacked 3 1006385289)), (anchor3_25 ^^^ (sparsePacked 2 907917)), (common3 ||| (sparsePacked 7 1162108794628351650953)), (common3 ||| (sparsePacked 6 1080562223044501641))]
def anchor3_26 : Nat := (sparsePacked 12 1329076965647803632799082540717674496)
def chunk3_26 : List Nat := [anchor3_26, (common3 ||| (sparsePacked 3 939102345)), (common3 ||| (sparsePacked 3 929599625)), (common3 ||| (sparsePacked 5 1090646714101897)), (common3 ||| (sparsePacked 3 948449417)), (common3 ||| (sparsePacked 3 1056452624)), (common3 ||| (sparsePacked 3 929575049)), (common3 ||| (sparsePacked 3 685256841))]
def anchor3_27 : Nat := (sparsePacked 11 1297915544026186731400980073667584)
def chunk3_27 : List Nat := [anchor3_27, (common3 ||| (sparsePacked 3 642265225)), (common3 ||| (sparsePacked 3 549964937)), (common3 ||| (sparsePacked 4 1030216829065)), (common3 ||| (sparsePacked 3 948258953)), (common3 ||| (sparsePacked 3 938821769)), (common3 ||| (sparsePacked 3 549800073)), (common3 ||| (sparsePacked 3 938765449))]
def anchor3_28 : Nat := (sparsePacked 10 1267495648368224638179243842560)
def chunk3_28 : List Nat := [anchor3_28, (common3 ||| (sparsePacked 4 1082297428105)), (common3 ||| (sparsePacked 3 1022634121)), (common3 ||| (sparsePacked 4 1030707488905)), (common3 ||| (sparsePacked 3 948185225)), (common3 ||| (sparsePacked 3 929310857)), (common3 ||| (sparsePacked 3 794044553)), (common3 ||| (sparsePacked 3 642001033))]
def anchor3_29 : Nat := (sparsePacked 10 1267436220742192094823368888320)
def chunk3_29 : List Nat := [anchor3_29, (common3 ||| (sparsePacked 3 414460041)), (common3 ||| (sparsePacked 3 354691209)), (common3 ||| (sparsePacked 5 1108032305233033)), (common3 ||| (sparsePacked 5 1090440119188617)), (common3 ||| (sparsePacked 9 1218559391610671446797460550)), (common3 ||| (sparsePacked 5 1055255747099785)), (common3 ||| (sparsePacked 6 1060466594946481289))]
def anchor3_30 : Nat := (sparsePacked 12 1329076986692881193285057708196748288)
def chunk3_30 : List Nat := [anchor3_30, (anchor3_30 ^^^ (sparsePacked 3 948830070)), (anchor3_30 ^^^ (sparsePacked 5 994920316272896)), (anchor3_30 ^^^ (sparsePacked 5 1108179810882116)), (anchor3_30 ^^^ (sparsePacked 3 948829522)), (anchor3_30 ^^^ (sparsePacked 5 1108179810527302)), (common3 ||| (sparsePacked 7 1162108209220631536769)), (common3 ||| (sparsePacked 3 1022542985))]
def anchor3_31 : Nat := (sparsePacked 10 1267573019620679747834286824448)
def chunk3_31 : List Nat := [anchor3_31, (common3 ||| (sparsePacked 3 948094089)), (common3 ||| (sparsePacked 4 961184670739)), (common3 ||| (sparsePacked 3 929219721)), (common3 ||| (sparsePacked 3 641909897)), (common3 ||| (sparsePacked 3 549635209)), (common3 ||| (sparsePacked 3 354600073)), (common3 ||| (sparsePacked 7 1161291716341907203121))]
def anchor3_32 : Nat := (sparsePacked 22 1684970677533653801269001107557242938831981277701844040880506323968)
def chunk3_32 : List Nat := [anchor3_32, (common3 ||| (sparsePacked 5 843874368140425)), (common3 ||| (sparsePacked 5 843874368121993)), (common3 ||| (sparsePacked 3 948829312)), (common3 ||| (sparsePacked 3 939102336)), (common3 ||| (sparsePacked 3 939046016)), (common3 ||| (sparsePacked 5 984465914743936)), (common3 ||| (sparsePacked 3 938765440))]
def anchor3_33 : Nat := (sparsePacked 12 1329076986692784184050969666089195520)
def chunk3_33 : List Nat := [anchor3_33, (common3 ||| (sparsePacked 3 938615936)), (common3 ||| (sparsePacked 9 1218539261773881796368670823)), (common3 ||| (sparsePacked 6 1134765819389123600)), (common3 ||| (sparsePacked 4 1081612765287)), (common3 ||| (sparsePacked 4 1081900339303)), (common3 ||| (sparsePacked 3 1056452711)), (common3 ||| (sparsePacked 3 1056320615))]
def anchor3_34 : Nat := (sparsePacked 12 1329207493850584922998856895659295744)
def chunk3_34 : List Nat := [anchor3_34, (common3 ||| (sparsePacked 5 1108032556735558)), (common3 ||| (sparsePacked 9 1199178744349717018190086176)), (common3 ||| (sparsePacked 5 1090621994171479)), (common3 ||| (sparsePacked 3 1039807575)), (common3 ||| (sparsePacked 3 1039765591)), (common3 ||| (sparsePacked 4 1064432846935)), (common3 ||| (sparsePacked 3 1039411287))]
def anchor3_35 : Nat := (sparsePacked 10 1267611705246907415950678645760)
def chunk3_35 : List Nat := [anchor3_35, (common3 ||| (sparsePacked 3 987635794)), (common3 ||| (sparsePacked 9 1218521575929381390972420112)), (common3 ||| (sparsePacked 9 1218294494924411914666719302)), (common3 ||| (sparsePacked 7 1162108794117823749191)), (common3 ||| (sparsePacked 10 1247763690134355658421954831430)), (common3 ||| (sparsePacked 4 1030718502982)), (common3 ||| (sparsePacked 8 1189979747808326682288198))]
def anchor3_36 : Nat := (sparsePacked 9 1237864344024338735840696320)
def chunk3_36 : List Nat := [anchor3_36, (anchor3_36 ^^^ (sparsePacked 2 982969)), (anchor3_36 ^^^ (sparsePacked 2 926591)), (common3 ||| (sparsePacked 3 1000209478)), (anchor3_36 ^^^ (sparsePacked 3 948698863)), (common3 ||| (sparsePacked 4 971467635782)), (common3 ||| (sparsePacked 4 961803959366)), (common3 ||| (sparsePacked 9 1218113889848611527676989444))]
def anchor3_37 : Nat := (sparsePacked 9 1237864276973541319293081600)
def chunk3_37 : List Nat := [anchor3_37, (common3 ||| (sparsePacked 3 999919686)), (common3 ||| (sparsePacked 7 1043230404474711412806)), (common3 ||| (sparsePacked 3 939102278)), (common3 ||| (sparsePacked 4 824348086342)), (common3 ||| (sparsePacked 3 662278214)), (common3 ||| (sparsePacked 4 824348063814)), (common3 ||| (sparsePacked 3 939045958))]
def anchor3_38 : Nat := (sparsePacked 9 1237857193423720257802016768)
def chunk3_38 : List Nat := [anchor3_38, (common3 ||| (sparsePacked 6 1116822235240273924)), (common3 ||| (sparsePacked 3 948449350)), (common3 ||| (sparsePacked 4 824347996230)), (common3 ||| (sparsePacked 5 1108272823630918)), (common3 ||| (sparsePacked 5 1090646277848134)), (common3 ||| (sparsePacked 5 1090639835397190)), (common3 ||| (sparsePacked 6 1116802419321699398))]
def anchor3_39 : Nat := (sparsePacked 12 1329187272295004040085718506830632960)
def chunk3_39 : List Nat := [anchor3_39, (anchor3_39 ^^^ (sparsePacked 3 939261194)), (anchor3_39 ^^^ (sparsePacked 6 1134766093445113860)), (anchor3_39 ^^^ (sparsePacked 3 939102474)), (anchor3_39 ^^^ (sparsePacked 5 984647559555104)), (anchor3_39 ^^^ (sparsePacked 3 939012362)), (common3 ||| (sparsePacked 4 1081612765254)), (common3 ||| (sparsePacked 3 1005930566))]
def anchor3_40 : Nat := (sparsePacked 9 1237857193423595934604924928)
def chunk3_40 : List Nat := [anchor3_40, (common3 ||| (sparsePacked 3 948258886)), (common3 ||| (sparsePacked 4 961392494662)), (common3 ||| (sparsePacked 4 824347805766)), (common3 ||| (sparsePacked 4 657679796294)), (common3 ||| (sparsePacked 9 1198649322340863667928635458)), (common3 ||| (sparsePacked 5 1090165207808070)), (common3 ||| (sparsePacked 3 938765382))]
def anchor3_41 : Nat := (sparsePacked 14 1393775077176239714836583977281337832783872)
def chunk3_41 : List Nat := [anchor3_41, (common3 ||| (sparsePacked 3 999565382)), (common3 ||| (sparsePacked 4 1030707488838)), (common3 ||| (sparsePacked 3 948185158)), (common3 ||| (sparsePacked 3 794044486)), (common3 ||| (sparsePacked 4 824347732038)), (common3 ||| (sparsePacked 3 642000966)), (common3 ||| (sparsePacked 3 549726278))]
def anchor3_42 : Nat := (sparsePacked 11 1297854690118054195722623774693376)
def chunk3_42 : List Nat := [anchor3_42, (common3 ||| (sparsePacked 3 354691142)), (common3 ||| (sparsePacked 3 350496838)), (common3 ||| (sparsePacked 5 1054621872232485)), (common3 ||| (sparsePacked 4 1023461627953)), (common3 ||| (sparsePacked 3 641909830)), (common3 ||| (sparsePacked 4 824347640902)), (common3 ||| (sparsePacked 3 549635142))]
def anchor3_43 : Nat := (sparsePacked 12 1329187211441099598231818153350993920)
def chunk3_43 : List Nat := [anchor3_43, (common3 ||| (sparsePacked 3 354600006)), (common3 ||| (sparsePacked 3 279102534)), (anchor3_43 ^^^ (sparsePacked 7 885026201472087504009)), (common3 ||| (sparsePacked 8 1189740898841770341835846)), (common3 ||| (sparsePacked 3 1005724742)), (common3 ||| (sparsePacked 3 999433286)), (common3 ||| (sparsePacked 3 948053062))]
def anchor3_44 : Nat := (sparsePacked 9 1237788719109594108927219712)
def chunk3_44 : List Nat := [anchor3_44, (common3 ||| (sparsePacked 3 929178694)), (common3 ||| (sparsePacked 3 641868870)), (common3 ||| (sparsePacked 6 1060419954430527558)), (common3 ||| (sparsePacked 3 217195590)), (common3 ||| (sparsePacked 3 185738310)), (common3 ||| (sparsePacked 5 1090165207555142)), (common3 ||| (sparsePacked 3 1006385216))]
def anchor3_45 : Nat := (sparsePacked 11 1297994772167450316152069059313664)
def chunk3_45 : List Nat := [anchor3_45, (common3 ||| (sparsePacked 3 642074688)), (common3 ||| (sparsePacked 4 1029904172096)), (common3 ||| (sparsePacked 3 1005724736)), (common3 ||| (sparsePacked 3 1005656128)), (common3 ||| (sparsePacked 4 1040388595767)), (common3 ||| (sparsePacked 4 1030538467383)), (common3 ||| (sparsePacked 3 1006211127))]
def anchor3_46 : Nat := (sparsePacked 9 1237864276973320239072730112)
def chunk3_46 : List Nat := [anchor3_46, (common3 ||| (sparsePacked 7 1106660174282462649397)), (anchor3_46 ^^^ (sparsePacked 2 346249)), (anchor3_46 ^^^ (sparsePacked 2 346176)), (common3 ||| (sparsePacked 8 1189999405796812543524880)), (common3 ||| (sparsePacked 3 401877037)), (common3 ||| (sparsePacked 7 1162072730274945358887)), (common3 ||| (sparsePacked 3 1040148517))]
def anchor3_47 : Nat := (sparsePacked 10 1267611773907243159006594765824)
def chunk3_47 : List Nat := [anchor3_47, (anchor3_47 ^^^ (sparsePacked 11 1277752146160599137030801782630792)), (common3 ||| (sparsePacked 5 1108273226693669)), (common3 ||| (sparsePacked 7 1162107682324494531621)), (common3 ||| (sparsePacked 6 1134836599762295845)), (anchor3_47 ^^^ (sparsePacked 4 1082298072943)), (common3 ||| (sparsePacked 3 1039765541)), (common3 ||| (sparsePacked 3 1034522661))]
def anchor3_48 : Nat := (sparsePacked 12 1329076965647803632799082521370334208)
def chunk3_48 : List Nat := [anchor3_48, (common3 ||| (sparsePacked 12 1308296370336198253728071365275194404)), (common3 ||| (sparsePacked 3 804884517)), (common3 ||| (sparsePacked 3 786010149)), (common3 ||| (sparsePacked 3 804861989)), (common3 ||| (sparsePacked 5 1108170130371621)), (common3 ||| (sparsePacked 3 1034432549)), (common3 ||| (sparsePacked 5 1090646714101797))]
def anchor3_49 : Nat := (sparsePacked 9 1237799344434305104648115200)
def chunk3_49 : List Nat := [anchor3_49, (common3 ||| (sparsePacked 6 1134766213501038629)), (common3 ||| (sparsePacked 5 984887137415205)), (common3 ||| (sparsePacked 3 642265125)), (common3 ||| (sparsePacked 3 549964837)), (common3 ||| (sparsePacked 5 1108238463859749)), (common3 ||| (sparsePacked 5 1090646277815333)), (common3 ||| (sparsePacked 5 1085148719676453))]
def anchor3_50 : Nat := (sparsePacked 11 1297994842399665127223890753393664)
def chunk3_50 : List Nat := [anchor3_50, (anchor3_50 ^^^ (sparsePacked 2 926591)), (anchor3_50 ^^^ (sparsePacked 4 1082206846831)), (anchor3_50 ^^^ (sparsePacked 2 926463)), (anchor3_50 ^^^ (sparsePacked 2 926308)), (anchor3_50 ^^^ (sparsePacked 5 1108179476283456)), (anchor3_50 ^^^ (sparsePacked 2 926220)), (common3 ||| (sparsePacked 5 1107571471688741))]
def anchor3_51 : Nat := (sparsePacked 10 1267611705246907593110563361792)
def chunk3_51 : List Nat := [anchor3_51, (common3 ||| (sparsePacked 5 1085044384942117)), (common3 ||| (sparsePacked 4 971467212837)), (common3 ||| (sparsePacked 6 1134766213452613669)), (common3 ||| (sparsePacked 3 642074661)), (common3 ||| (sparsePacked 3 549799973)), (common3 ||| (sparsePacked 8 1132777042451191994291204)), (common3 ||| (sparsePacked 8 1133089524711293001672741))]
def anchor3_52 : Nat := (sparsePacked 14 1393775140923970703417539301700907673097216)
def chunk3_52 : List Nat := [anchor3_52, (common3 ||| (sparsePacked 3 1039411237)), (common3 ||| (sparsePacked 3 1034168357)), (common3 ||| (sparsePacked 4 1030707488805)), (common3 ||| (sparsePacked 3 948185125)), (common3 ||| (sparsePacked 3 804530213)), (common3 ||| (sparsePacked 3 794044453)), (common3 ||| (sparsePacked 3 642000933))]
def anchor3_53 : Nat := (sparsePacked 9 1237730684318546967581987840)
def chunk3_53 : List Nat := [anchor3_53, (common3 ||| (sparsePacked 3 401877029)), (common3 ||| (sparsePacked 3 354691109)), (common3 ||| (sparsePacked 3 317990949)), (common3 ||| (sparsePacked 3 804519973)), (common3 ||| (sparsePacked 4 1064263894053)), (common3 ||| (sparsePacked 3 1034077221)), (common3 ||| (sparsePacked 3 948093989))]
def anchor3_54 : Nat := (sparsePacked 12 1329207554744692538341381880614523904)
def chunk3_54 : List Nat := [anchor3_54, (common3 ||| (sparsePacked 3 804439077)), (common3 ||| (sparsePacked 4 657594696741)), (common3 ||| (sparsePacked 3 549635109)), (common3 ||| (sparsePacked 13 1339778538275189447403023617047825257505)), (common3 ||| (sparsePacked 3 354599973)), (common3 ||| (sparsePacked 3 279102501)), (common3 ||| (sparsePacked 7 1162072255480342914085))]
def anchor3_55 : Nat := (sparsePacked 9 1237730779039380111159759872)
def chunk3_55 : List Nat := [anchor3_55, (common3 ||| (sparsePacked 8 1189888617037079620129808)), (common3 ||| (sparsePacked 3 1034036261)), (common3 ||| (sparsePacked 3 1022501925)), (common3 ||| (sparsePacked 3 948053029)), (common3 ||| (sparsePacked 3 929178661)), (common3 ||| (sparsePacked 8 1189999315921087650472997)), (common3 ||| (sparsePacked 3 641868837))]
def anchor3_56 : Nat := (sparsePacked 9 1237730684318546829069292544)
def chunk3_56 : List Nat := [anchor3_56, (common3 ||| (sparsePacked 3 279061541)), (common3 ||| (sparsePacked 5 843874368103461)), (common3 ||| (sparsePacked 3 185738277)), (common3 ||| (sparsePacked 3 1039227941)), (common3 ||| (sparsePacked 3 1033967653)), (common3 ||| (sparsePacked 3 999364645)), (common3 ||| (sparsePacked 3 947984421))]
def anchor3_57 : Nat := (sparsePacked 11 1298054252680363788658027402400768)
def chunk3_57 : List Nat := [anchor3_57, (common3 ||| (sparsePacked 4 824347531301)), (common3 ||| (sparsePacked 3 641800229)), (common3 ||| (sparsePacked 3 549525541)), (common3 ||| (sparsePacked 5 1090165207537701)), (common3 ||| (sparsePacked 6 1134836186992416805)), (common3 ||| (sparsePacked 3 354490405)), (common3 ||| (sparsePacked 3 278992933))]
def anchor3_58 : Nat := (sparsePacked 9 1237730684191018854031332352)
def chunk3_58 : List Nat := [anchor3_58, (common3 ||| (sparsePacked 3 108075045)), (common3 ||| (sparsePacked 5 1054980801879077)), (common3 ||| (sparsePacked 3 1040064544)), (common3 ||| (sparsePacked 3 1039176736)), (common3 ||| (sparsePacked 3 1039924256)), (common3 ||| (sparsePacked 3 1039807520)), (common3 ||| (sparsePacked 3 1039765536))]
def anchor3_59 : Nat := (sparsePacked 10 1267611705246907593110563356672)
def chunk3_59 : List Nat := [anchor3_59, (common3 ||| (sparsePacked 3 1039411232)), (common3 ||| (sparsePacked 4 1064263894048)), (common3 ||| (sparsePacked 3 641909792)), (common3 ||| (sparsePacked 3 1039227936)), (common3 ||| (sparsePacked 8 1057514511362605165079571)), (common3 ||| (sparsePacked 8 1171072992139323777244179)), (common3 ||| (sparsePacked 3 1056944147))]
def anchor3_60 : Nat := (sparsePacked 14 1393775243527682281481013268765428467911680)
def chunk3_60 : List Nat := [anchor3_60, (common3 ||| (sparsePacked 3 1053696019)), (common3 ||| (sparsePacked 6 1080732793471237139)), (common3 ||| (sparsePacked 5 1108273226677267)), (common3 ||| (sparsePacked 10 1246583836427346300417547313171)), (common3 ||| (sparsePacked 5 1090587625094163)), (common3 ||| (sparsePacked 7 1162072728761666305043)), (common3 ||| (sparsePacked 5 1104940197674003))]
def anchor3_61 : Nat := (sparsePacked 12 1329187351582594290162516613519133696)
def chunk3_61 : List Nat := [anchor3_61, (anchor3_61 ^^^ (sparsePacked 1 863)), (common3 ||| (sparsePacked 6 1134475655768510483)), (common3 ||| (sparsePacked 5 1104714548744211)), (common3 ||| (sparsePacked 6 1018779544699637779)), (common3 ||| (sparsePacked 5 1090577927606291)), (anchor3_61 ^^^ (sparsePacked 3 1040055908)), (anchor3_61 ^^^ (sparsePacked 6 1116751710873205260))]
def anchor3_62 : Nat := (sparsePacked 14 1393753873255755735445811388611863417736192)
def chunk3_62 : List Nat := [anchor3_62, (common3 ||| (sparsePacked 3 1056452627)), (common3 ||| (sparsePacked 3 1053306899)), (common3 ||| (sparsePacked 3 948449299)), (common3 ||| (sparsePacked 3 642265107)), (common3 ||| (sparsePacked 3 569913363)), (common3 ||| (sparsePacked 3 1053293587)), (common3 ||| (sparsePacked 5 1090577927502867))]
def anchor3_63 : Nat := (sparsePacked 9 1237730684417736266239462400)
def chunk3_63 : List Nat := [anchor3_63, (common3 ||| (sparsePacked 3 549977107)), (common3 ||| (sparsePacked 3 537394195)), (common3 ||| (sparsePacked 3 549964819)), (common3 ||| (sparsePacked 3 1056320531)), (common3 ||| (sparsePacked 5 1107757245990931)), (common3 ||| (sparsePacked 5 1104835594242067)), (common3 ||| (sparsePacked 3 948258835))]
def anchor3_64 : Nat := (sparsePacked 16 1461456861403027325830297072657972768810720053248)
def chunk3_64 : List Nat := [anchor3_64, (common3 ||| (sparsePacked 5 1055255948511251)), (common3 ||| (sparsePacked 3 642074643)), (common3 ||| (sparsePacked 3 549799955)), (common3 ||| (sparsePacked 3 393562131)), (common3 ||| (sparsePacked 3 536164371)), (common3 ||| (sparsePacked 7 1106516061447054753811)), (common3 ||| (sparsePacked 6 1116751797524113427))]
def anchor3_65 : Nat := (sparsePacked 9 1237917403596252445271936000)
def chunk3_65 : List Nat := [anchor3_65, (common3 ||| (sparsePacked 5 1108238916659219)), (common3 ||| (sparsePacked 3 948185107)), (common3 ||| (sparsePacked 3 794044435)), (common3 ||| (sparsePacked 5 1055255948437523)), (common3 ||| (sparsePacked 3 642000915)), (common3 ||| (sparsePacked 3 549726227)), (common3 ||| (sparsePacked 3 401877011))]
def anchor3_66 : Nat := (sparsePacked 9 1237730684191240013759925248)
def chunk3_66 : List Nat := [anchor3_66, (common3 ||| (sparsePacked 11 1277392486243316850788438163606545)), (common3 ||| (sparsePacked 3 1052951571)), (common3 ||| (sparsePacked 4 1029904172051)), (common3 ||| (sparsePacked 3 948093971)), (common3 ||| (sparsePacked 8 1170999133373312139412499)), (common3 ||| (sparsePacked 5 1055255948346387)), (common3 ||| (sparsePacked 4 657315613698))]
def anchor3_67 : Nat := (sparsePacked 9 1237730684318546872018947072)
def chunk3_67 : List Nat := [anchor3_67, (common3 ||| (sparsePacked 3 536003603)), (common3 ||| (sparsePacked 3 354599955)), (common3 ||| (sparsePacked 3 279102483)), (common3 ||| (sparsePacked 3 535999507)), (common3 ||| (sparsePacked 7 1143553840532477214739)), (common3 ||| (sparsePacked 5 1055255948323859)), (common3 ||| (sparsePacked 3 1052910611))]
def anchor3_68 : Nat := (sparsePacked 11 1298054368850579267251319038036992)
def chunk3_68 : List Nat := [anchor3_68, (common3 ||| (sparsePacked 3 948053011)), (common3 ||| (sparsePacked 3 929178643)), (common3 ||| (sparsePacked 5 1090577927119891)), (common3 ||| (sparsePacked 5 1055255948305427)), (common3 ||| (sparsePacked 3 641868819)), (common3 ||| (sparsePacked 3 549594131)), (common3 ||| (sparsePacked 3 354558995))]
def anchor3_69 : Nat := (sparsePacked 9 1237730684191160710410030080)
def chunk3_69 : List Nat := [anchor3_69, (common3 ||| (sparsePacked 5 843874368103443)), (common3 ||| (sparsePacked 3 162669587)), (common3 ||| (sparsePacked 5 1090577927068691)), (common3 ||| (sparsePacked 3 1052842003)), (common3 ||| (sparsePacked 5 1090577927051283)), (common3 ||| (sparsePacked 5 1055255948236819)), (common3 ||| (sparsePacked 3 999364627))]
def anchor3_70 : Nat := (sparsePacked 9 1237799344434180546250165248)
def chunk3_70 : List Nat := [anchor3_70, (common3 ||| (sparsePacked 4 824347531283)), (common3 ||| (sparsePacked 3 641800211)), (common3 ||| (sparsePacked 3 549525523)), (common3 ||| (sparsePacked 5 1090165207537683)), (common3 ||| (sparsePacked 4 362998174739)), (common3 ||| (sparsePacked 3 278992915)), (common3 ||| (sparsePacked 3 143726611))]
def anchor3_71 : Nat := (sparsePacked 9 1237730684190999028462275584)
def chunk3_71 : List Nat := [anchor3_71, (common3 ||| (sparsePacked 5 1055255948221459)), (common3 ||| 0x80002000080000), (common3 ||| (sparsePacked 3 1052808211)), (common3 ||| (sparsePacked 3 1033933843)), (common3 ||| (sparsePacked 3 947950611)), (common3 ||| (sparsePacked 5 1108170129839123)), (common3 ||| (sparsePacked 5 1090577927017491))]
def anchor3_72 : Nat := (sparsePacked 11 1297994772188721799992493804112896)
def chunk3_72 : List Nat := [anchor3_72, (common3 ||| (sparsePacked 3 641766419)), (common3 ||| (sparsePacked 3 549491731)), (anchor3_72 ^^^ (sparsePacked 5 844080795286794)), (common3 ||| (sparsePacked 3 185635859)), (common3 ||| (sparsePacked 3 143692819)), (common3 ||| (sparsePacked 9 1218539261755726522788225040)), (common3 ||| (sparsePacked 4 1081900339216))]
def anchor3_73 : Nat := (sparsePacked 9 1237920945371114736018538496)
def chunk3_73 : List Nat := [anchor3_73, (common3 ||| (sparsePacked 6 1134836563761760272)), (anchor3_73 ^^^ (sparsePacked 4 424387200049)), (common3 ||| (sparsePacked 3 354599952)), (anchor3_73 ^^^ (sparsePacked 2 404499)), (common3 ||| (sparsePacked 5 576692787617796)), (common3 ||| (sparsePacked 3 536164364)), (common3 ||| (sparsePacked 3 535999500))]
def anchor3_74 : Nat := (sparsePacked 13 1360899383610262225976506435349197621248)
def chunk3_74 : List Nat := [anchor3_74, (common3 ||| (sparsePacked 3 804416522)), (common3 ||| (sparsePacked 6 1008292991712894977)), (common3 ||| (sparsePacked 3 938765321)), (common3 ||| (sparsePacked 3 1064841224)), (common3 ||| (sparsePacked 3 1056452616)), (common3 ||| (sparsePacked 7 1143625968886503188488)), (common3 ||| (sparsePacked 5 984887137415176))]
def anchor3_75 : Nat := (sparsePacked 9 1237730684318643880297766912)
def chunk3_75 : List Nat := [anchor3_75, (common3 ||| (sparsePacked 3 549799944)), (common3 ||| (sparsePacked 3 1064577032)), (common3 ||| (sparsePacked 6 1134836651318847496)), (common3 ||| (sparsePacked 3 948185096)), (common3 ||| (sparsePacked 3 642000904)), (common3 ||| (sparsePacked 3 401877000)), (common3 ||| (sparsePacked 3 354691080))]
def anchor3_76 : Nat := (sparsePacked 10 1267436220742192094866318565376)
def chunk3_76 : List Nat := [anchor3_76, (common3 ||| (sparsePacked 3 1064444936)), (common3 ||| (sparsePacked 4 1082297295880)), (common3 ||| (sparsePacked 3 1022501896)), (common3 ||| (sparsePacked 3 1005724680)), (common3 ||| (sparsePacked 3 948053000)), (common3 ||| (sparsePacked 3 929178632)), (common3 ||| (sparsePacked 3 641868808))]
def anchor3_77 : Nat := (sparsePacked 9 1237730684318546829069262848)
def chunk3_77 : List Nat := [anchor3_77, (common3 ||| (sparsePacked 3 354558984)), (common3 ||| (sparsePacked 3 279061512)), (common3 ||| (sparsePacked 5 843874368103432)), (common3 ||| (sparsePacked 3 185738248)), (common3 ||| (sparsePacked 3 549583880)), (common3 ||| (sparsePacked 3 279051272)), (common3 ||| (sparsePacked 3 143784968))]
def anchor3_78 : Nat := (sparsePacked 9 1237730684318546809690529792)
def chunk3_78 : List Nat := [anchor3_78, (common3 ||| (sparsePacked 3 278992904)), (common3 ||| (sparsePacked 3 143726600)), (anchor3_78 ^^^ 0x400000002000000000), (common3 ||| (sparsePacked 3 278959112)), (common3 ||| (sparsePacked 3 143692808)), (anchor3_78 ^^^ 0x400000000000080000), (common3 ||| (sparsePacked 3 278940680))]
def anchor3_79 : Nat := (sparsePacked 9 1237730684191018853977825280)
def chunk3_79 : List Nat := [anchor3_79, (common3 ||| (sparsePacked 6 1080597903923220482)), (common3 ||| (sparsePacked 3 1005640710)), (common3 ||| (sparsePacked 3 1039807493)), (common3 ||| (sparsePacked 3 1039227909)), (common3 ||| (sparsePacked 5 1089655756820481)), (common3 ||| (sparsePacked 3 1069035524)), (common3 ||| (sparsePacked 3 948449284))]
def anchor3_80 : Nat := (sparsePacked 11 1297915544026186731400980054675456)
def chunk3_80 : List Nat := [anchor3_80, (common3 ||| (sparsePacked 3 549964804)), (common3 ||| (sparsePacked 3 549878788)), (common3 ||| (sparsePacked 3 549799940)), (common3 ||| (sparsePacked 3 549635076)), (common3 ||| (sparsePacked 3 1068570628)), (common3 ||| (sparsePacked 3 999364612)), (common3 ||| (sparsePacked 3 947984388))]
def anchor3_81 : Nat := (sparsePacked 9 1237788719109594089548419072)
def chunk3_81 : List Nat := [anchor3_81, (common3 ||| (sparsePacked 3 435230724)), (common3 ||| (sparsePacked 3 354490372)), (common3 ||| (sparsePacked 3 278992900)), (common3 ||| (sparsePacked 3 185669636)), (common3 ||| (sparsePacked 3 143726596)), (common3 ||| (sparsePacked 3 1068536836)), (common3 ||| (sparsePacked 3 1033933828))]
def anchor3_82 : Nat := (sparsePacked 10 1267506528795449260422433083392)
def chunk3_82 : List Nat := [anchor3_82, (common3 ||| (sparsePacked 5 1108170129839108)), (common3 ||| (sparsePacked 3 641766404)), (common3 ||| (sparsePacked 3 549491716)), (common3 ||| (sparsePacked 3 435196932)), (common3 ||| (sparsePacked 3 278959108)), (common3 ||| (sparsePacked 3 185635844)), (common3 ||| (sparsePacked 3 143692804))]
def anchor3_83 : Nat := (sparsePacked 9 1237730684190999010174046208)
def chunk3_83 : List Nat := [anchor3_83, (common3 ||| (sparsePacked 3 549473284)), (anchor3_83 ^^^ 0x2000080000), (common3 ||| 0x2000080010), (common3 ||| (sparsePacked 7 1161436798872399644673)), (common3 ||| (sparsePacked 3 1070868482)), (common3 ||| (sparsePacked 4 1064357140482)), (common3 ||| (sparsePacked 5 1108238916659202))]
def anchor3_84 : Nat := (sparsePacked 10 1267506586735519474597453891584)
def chunk3_84 : List Nat := [anchor3_84, (common3 ||| (sparsePacked 3 720644098)), (common3 ||| (sparsePacked 3 642000898)), (common3 ||| (sparsePacked 3 549726210)), (common3 ||| (sparsePacked 3 401876994)), (common3 ||| (sparsePacked 3 279102466)), (common3 ||| (sparsePacked 3 279061506)), (common3 ||| (sparsePacked 3 1070667778))]
def anchor3_85 : Nat := (sparsePacked 9 1237857193423595699404015616)
def chunk3_85 : List Nat := [anchor3_85, (common3 ||| (sparsePacked 3 947984386)), (common3 ||| (sparsePacked 3 938547202)), (common3 ||| (sparsePacked 5 1108032556701698)), (common3 ||| (sparsePacked 3 720443394)), (common3 ||| (sparsePacked 3 641800194)), (common3 ||| (sparsePacked 3 549525506)), (common3 ||| (sparsePacked 5 1090165207537666))]
def anchor3_86 : Nat := (sparsePacked 9 1237730684191239855868479488)
def chunk3_86 : List Nat := [anchor3_86, (common3 ||| (sparsePacked 3 185669634)), (common3 ||| (sparsePacked 3 143726594)), (common3 ||| (sparsePacked 3 278959106)), (common3 ||| 0x400000002000000004), (common3 ||| (sparsePacked 3 1070615554)), (common3 ||| (sparsePacked 3 1052789762)), (common3 ||| (sparsePacked 3 947932162))]
def anchor3_87 : Nat := (sparsePacked 11 1298034445620845756642150382045184)
def chunk3_87 : List Nat := [anchor3_87, (common3 ||| (sparsePacked 5 1055255948184578)), (common3 ||| (sparsePacked 3 720391170)), (common3 ||| (sparsePacked 4 562919656450)), (common3 ||| (sparsePacked 3 535841794)), (common3 ||| (sparsePacked 3 354438146)), (common3 ||| (sparsePacked 3 143674370)), (common3 ||| 0x400000000000080004)]
def anchor3_88 : Nat := (sparsePacked 9 1237730684190998974721689600)
def chunk3_88 : List Nat := [anchor3_88, (common3 ||| (sparsePacked 3 1071784961)), (common3 ||| (sparsePacked 4 1082297295873)), (common3 ||| (sparsePacked 3 1022501889)), (common3 ||| (sparsePacked 3 1005724673)), (common3 ||| (sparsePacked 3 948052993)), (common3 ||| (sparsePacked 3 929178625)), (common3 ||| (sparsePacked 3 888284161))]
def anchor3_89 : Nat := (sparsePacked 9 1237730684417626020871406592)
def chunk3_89 : List Nat := [anchor3_89, (common3 ||| (sparsePacked 3 549594113)), (common3 ||| (sparsePacked 3 354558977)), (common3 ||| (sparsePacked 3 279061505)), (common3 ||| (sparsePacked 5 843874368103425)), (common3 ||| (sparsePacked 3 185738241)), (common3 ||| (sparsePacked 3 143726593)), (common3 ||| (sparsePacked 3 1071682561))]
def anchor3_90 : Nat := (sparsePacked 9 1237896152947079373942424576)
def chunk3_90 : List Nat := [anchor3_90, (common3 ||| (sparsePacked 3 947950593)), (common3 ||| (sparsePacked 5 1108170129839105)), (common3 ||| (sparsePacked 3 888181761)), (common3 ||| (sparsePacked 3 804295681)), (common3 ||| (sparsePacked 3 641766401)), (common3 ||| (sparsePacked 3 549491713)), (common3 ||| (sparsePacked 5 1054980801860609))]
def anchor3_91 : Nat := (sparsePacked 9 1237730684191239855833875456)
def chunk3_91 : List Nat := [anchor3_91, (common3 ||| (sparsePacked 3 278959105)), (common3 ||| (sparsePacked 3 185635841)), (common3 ||| (sparsePacked 3 143692801)), (common3 ||| 0x400000002000000002), (common3 ||| (sparsePacked 3 1071664129)), (common3 ||| (sparsePacked 3 1052789761)), (common3 ||| (sparsePacked 3 947932161))]
def anchor3_92 : Nat := (sparsePacked 11 1298034445620845756642150382044160)
def chunk3_92 : List Nat := [anchor3_92, (common3 ||| (sparsePacked 3 888163329)), (common3 ||| (sparsePacked 5 1055255948184577)), (common3 ||| (sparsePacked 3 641747969)), (common3 ||| (sparsePacked 3 549473281)), (common3 ||| (sparsePacked 3 535841793)), (common3 ||| (sparsePacked 3 354438145)), (common3 ||| (sparsePacked 3 278940673))]
def anchor3_93 : Nat := (sparsePacked 9 1237730684191062834442929152)
def chunk3_93 : List Nat := [anchor3_93, (common3 ||| (sparsePacked 3 143674369)), (common3 ||| 0x400000000000080002), (common3 ||| 0x2000080002)]
def layer3 : List Nat := chunk3_0 ++ chunk3_1 ++ chunk3_2 ++ chunk3_3 ++ chunk3_4 ++ chunk3_5 ++ chunk3_6 ++ chunk3_7 ++ chunk3_8 ++ chunk3_9 ++ chunk3_10 ++ chunk3_11 ++ chunk3_12 ++ chunk3_13 ++ chunk3_14 ++ chunk3_15 ++ chunk3_16 ++ chunk3_17 ++ chunk3_18 ++ chunk3_19 ++ chunk3_20 ++ chunk3_21 ++ chunk3_22 ++ chunk3_23 ++ chunk3_24 ++ chunk3_25 ++ chunk3_26 ++ chunk3_27 ++ chunk3_28 ++ chunk3_29 ++ chunk3_30 ++ chunk3_31 ++ chunk3_32 ++ chunk3_33 ++ chunk3_34 ++ chunk3_35 ++ chunk3_36 ++ chunk3_37 ++ chunk3_38 ++ chunk3_39 ++ chunk3_40 ++ chunk3_41 ++ chunk3_42 ++ chunk3_43 ++ chunk3_44 ++ chunk3_45 ++ chunk3_46 ++ chunk3_47 ++ chunk3_48 ++ chunk3_49 ++ chunk3_50 ++ chunk3_51 ++ chunk3_52 ++ chunk3_53 ++ chunk3_54 ++ chunk3_55 ++ chunk3_56 ++ chunk3_57 ++ chunk3_58 ++ chunk3_59 ++ chunk3_60 ++ chunk3_61 ++ chunk3_62 ++ chunk3_63 ++ chunk3_64 ++ chunk3_65 ++ chunk3_66 ++ chunk3_67 ++ chunk3_68 ++ chunk3_69 ++ chunk3_70 ++ chunk3_71 ++ chunk3_72 ++ chunk3_73 ++ chunk3_74 ++ chunk3_75 ++ chunk3_76 ++ chunk3_77 ++ chunk3_78 ++ chunk3_79 ++ chunk3_80 ++ chunk3_81 ++ chunk3_82 ++ chunk3_83 ++ chunk3_84 ++ chunk3_85 ++ chunk3_86 ++ chunk3_87 ++ chunk3_88 ++ chunk3_89 ++ chunk3_90 ++ chunk3_91 ++ chunk3_92 ++ chunk3_93

def common4 : Nat := (sparsePacked 6 1152726527481338880)
def anchor4_0 : Nat := (sparsePacked 29 1989232148191978052647915391778368448856820524488503705691992771549464755490018563213312)
def chunk4_0 : List Nat := [anchor4_0, 0x8000c000cc00c000800080008c002f0040c040004040404000400000400045008000a00080006000820020000800390000c0501040c0505000801010400051100800000008000800080008000800090000cc0000040c0044000000000404004500002000080000000200000008000b0000c40070004400540000001000040001, (common4 ||| (sparsePacked 15 1404903232997906709109871697943781348282044498)), (common4 ||| (sparsePacked 35 2257592603295002401883798732295596957660364194376049832346039723648690510257373190012506523768135814748164)), (common4 ||| (sparsePacked 24 1711525096043012598080582354259415548127314400198655814576478917328128008)), (common4 ||| (sparsePacked 18 1508522483722419439967579596398221065907855836119704676)), (common4 ||| (sparsePacked 34 2204712381216250812261873673958292184503766347055911379844344927039036127255117932180232744202213018632)), (common4 ||| (sparsePacked 7 1106495716397569680385))]
def anchor4_1 : Nat := (sparsePacked 10 1267640719466804854843092622336)
def chunk4_1 : List Nat := [anchor4_1, (common4 ||| (sparsePacked 9 1218559373362511004465945639)), (common4 ||| (sparsePacked 25 1780952478513381348232726513280176134963462418287425190498092914442796813320)), 0x8000e00088004000a800a00088005f0080004000800040008000500080005500a000700080007000200030002800130080a01070000050502080103000005110008040000800000008081000080805000080000000000400080004000800050000a00000008000400aaa00220a0a010600a000700000001000a20011000a0105, (common4 ||| (sparsePacked 19 1544659536829262535800309300060429183107266710764528880642)), (common4 ||| (sparsePacked 12 1199269543924427633874357347960328211)), (common4 ||| (sparsePacked 18 1503940603274617380320613463914806229175606938372800612)), (anchor4_1 ^^^ (sparsePacked 29 1973721180925519840314250898001647232444250371716290937682141711685177309773244527631376))]
def anchor4_2 : Nat := (sparsePacked 25 1809223733322344009085901110711607020536300777685668545679810252277160203264)
def chunk4_2 : List Nat := [anchor4_2, (common4 ||| (sparsePacked 21 1619743258143492191117153546545865019495671337491555932323222547)), (common4 ||| (sparsePacked 7 1106515850270960919607)), (common4 ||| (sparsePacked 59 3988820925083921647201232633282168871461729077557396640490514649421274931018347001586664869779771872447834364644585808190086872437519800591659513506457857672527344634072422978564)), (common4 ||| (sparsePacked 15 1382558962250722497005730631378444825394170884)), 0x80008000800080000800000000000000800040408000404000000000000001008000800080008000200020002000200080005050000050502000200010011111888800080888000008000000080800000888000000004444000000000000000088880080008000002a2a02020a0a0202008800c0008040d40023000300030011, (common4 ||| (sparsePacked 28 1912255318277701334438421126788209135003381752326737047274793586382644350754196828168)), (common4 ||| (sparsePacked 27 1889668887064326867435596898927000456590497688802740842160729131783974684714868740))]
def anchor4_3 : Nat := (sparsePacked 25 1809223733322266850951224405620194572024623512932861244632293253644099260416)
def chunk4_3 : List Nat := [anchor4_3, (common4 ||| (sparsePacked 20 1419997866878306573643762982251729606900601620803581022082066)), (common4 ||| (sparsePacked 18 1508363019733127897098727448864526133960737863955944456)), (common4 ||| (sparsePacked 6 1080159486819237933)), (common4 ||| (sparsePacked 5 843959380486163)), (common4 ||| (sparsePacked 12 1308049950716027612782061870258342929)), (common4 ||| (sparsePacked 35 2257522544922585562693143928085944422042741066442097136003734393908711883660409097707709527490502320996360)), (common4 ||| (sparsePacked 12 1245845123901973281987729289731150852))]
def anchor4_4 : Nat := (sparsePacked 18 1532472103964383328487444831591754931549749635714159616)
def chunk4_4 : List Nat := [anchor4_4, (anchor4_4 ^^^ (sparsePacked 22 1605933579147319499918343816132330097834176090841511794852243820593)), (common4 ||| (sparsePacked 9 1218294680391583600433240080)), (common4 ||| (sparsePacked 16 1391477185636555801479042065296926193929412542476)), (common4 ||| (sparsePacked 23 1711930182321375077266524133069207182397373847668931512661239626012680)), (common4 ||| (sparsePacked 31 2020642088682921406048237484019915614785866847235837996741467640257177536022322565560287629313)), (common4 ||| (sparsePacked 33 2153008082671167764519451900171631529007921358842013973065190146171763780939383607926048140586685444)), (common4 ||| (sparsePacked 52 3378711893105662064314439719728007332110638486977240612313488474940805082823422466152194783048113141341167648839337620387363903217741742165401719381574044690))]
def anchor4_5 : Nat := (sparsePacked 30 2037004703697720704056216443325304405867288787221396526708060615335820616699194041016782848)
def chunk4_5 : List Nat := [anchor4_5, (common4 ||| (sparsePacked 19 1520162150579546509680206824526739091819869185807077165074)), (common4 ||| (sparsePacked 9 927943243572081720926674946)), (common4 ||| (sparsePacked 42 2665294872612840295544977560113889866052003382454017086822397268609526676653184812850033421312542309527289492682107011423277058)), (common4 ||| (sparsePacked 57 3804036014963604347305675435590204125623076221972200293682552777675929181401878662454868803394840188264612749542498139902259838880917263507179331716747848937447608769581058)), (common4 ||| (sparsePacked 23 1698395598425222927360748801244446479510820004923083742833818993738760)), (common4 ||| (sparsePacked 6 1008494712943045769)), (common4 ||| (sparsePacked 18 1508456591913991045213100442467117685291313788477374564))]
def anchor4_6 : Nat := (sparsePacked 11 1297915543994310727117989439724544)
def chunk4_6 : List Nat := [anchor4_6, (common4 ||| (sparsePacked 26 1848998275339420631033341549631078260233127414652228807142536449173281207108610)), (common4 ||| (sparsePacked 50 3266947221142878133221033310779580603396063036290714719277894927148457051490618536308650550859606558203851906996114686218953446309650343239951670321154)), (common4 ||| (sparsePacked 23 1698423906651073532794368283681343106332034731351987564685681180564498)), (common4 ||| (sparsePacked 24 1739157349819116530604146478245437487457231258505104747148458636889592848)), (common4 ||| (sparsePacked 47 3000898950008299733529860299230619414190549926621209105913169424681226853115463350464413276220467110348066622109281310520700310656107528855556)), (common4 ||| (sparsePacked 10 1188130771963121740362767438867)), (common4 ||| (sparsePacked 14 1371953241300084158270809074292157256572932))]
def anchor4_7 : Nat := (sparsePacked 11 1297854777272970868809826489600000)
def chunk4_7 : List Nat := [anchor4_7, (common4 ||| (sparsePacked 12 1287527044279250337245060759773321235)), (common4 ||| (sparsePacked 23 1698423906674637208165721651550304035037232814730337528001309188364296)), (common4 ||| (sparsePacked 53 3459797524969203325576223666505891337257123447103310139971351391517797296795206541277003219121544436307885871648931738690837666729438444957241094866391609134088)), (common4 ||| (sparsePacked 13 1339778641079954020531251668544250848320)), (common4 ||| (sparsePacked 4 794970844426)), (common4 ||| (sparsePacked 72 5429296426833548545750418845495248076761457655076395834056953298696357550056152569132130340223508529346803373351561071295555742870298189987232544584365054168583108614401964501035226800437081348455863866585242418561032)), (common4 ||| (sparsePacked 13 1318427468848969615231337450408400459821))]
def anchor4_8 : Nat := (sparsePacked 20 1606925760255769990732483539744847096789854130016486516852736)
def chunk4_8 : List Nat := [anchor4_8, (common4 ||| (sparsePacked 32 2102512224563049982534936721330450266582159791823838818030800067919390748396122623407362628657154)), (anchor4_8 ^^^ (sparsePacked 37 2386045656866451051511913315524126255107782288024888044894338725972407823993136498827511477399647171154555194386)), (common4 ||| (sparsePacked 16 1438597290994024476774581455508320701430211271696)), (anchor4_8 ^^^ (sparsePacked 42 2702370932445722224245910455677799949678301575088226334165006926348090708769887002184694800216791172222033503101455617308524554)), (anchor4_8 ^^^ (sparsePacked 23 1711745729685115289987365456051540636768713776487753435710519486980098)), (common4 ||| (sparsePacked 12 1308377579533144933467003874990670864)), (common4 ||| (sparsePacked 24 1739121994501752702808864930691899243230899854681107623492969929018199042))]
def anchor4_9 : Nat := (sparsePacked 49 3196621642791629709457967788603419684537084133594948846122036929003339158035046613380325226273341047570417839249618163175061221719605826522716308480)
def chunk4_9 : List Nat := [anchor4_9, 0x8000f00080007000000030000800010080007000800070000000300000001100808030008000000020203000000011000080503000005050000010100000101080003000000010000800000008000700000000000000400000000000000001000080000000000000000a0008080201000080007000000070000a0030000a0005, (common4 ||| (sparsePacked 14 1298359167701154268439057968508084164805634)), (common4 ||| (sparsePacked 34 2204573331158247227597453165455270644332279290381692995688471539028025519359636069302401268819203989508)), (common4 ||| (sparsePacked 39 2482246943789392741290740500741124532266535237368788973030331745316325641220407890484872361861529457368288493600543762)), (anchor4_9 ^^^ (sparsePacked 60 4019589685705989224345046170705391321137950022478674311215123645132294694195797072823133491797386424281532087667451305973546737309596865640902322686233109573869084430691334943162369)), (common4 ||| (sparsePacked 47 3000855294165958828640653680929624785006351937706507784785882352584579062432327129287676699436956042551038526631846968005054934367943271716868)), (common4 ||| (sparsePacked 13 1339695483224267011817545078041868276772))]
def anchor4_10 : Nat := (sparsePacked 15 1427006418859431691355969512491987376744207360)
def chunk4_10 : List Nat := [anchor4_10, (common4 ||| (sparsePacked 22 1632237551138457764578684542657915717592819152666392501808816730118)), (common4 ||| (sparsePacked 20 1581731437688875984034823359303462291124702137807137249745959)), (common4 ||| (sparsePacked 9 1159963691470020602154208260)), (common4 ||| (sparsePacked 31 2083879784382709023251680562641512185571454920517137255228011299464034952178178869166185910273)), (common4 ||| (sparsePacked 5 935133920281773)), (common4 ||| (sparsePacked 16 1438620985538419524221697734579395291903153995792)), (common4 ||| (sparsePacked 6 978125102042475557))]
def anchor4_11 : Nat := (sparsePacked 15 1427225679028469467992661992736129575859273728)
def chunk4_11 : List Nat := [anchor4_11, (common4 ||| (sparsePacked 31 2083855912844499265726126375216244756017271929187365623851877610136939698207306767214943674369)), (common4 ||| (sparsePacked 8 1189999405957341298908231)), (anchor4_11 ^^^ (sparsePacked 42 2609722272902708803702833472134348636769666261675475001743782695640546718024852162246520229870217426054255417902302130539107332)), 0x80008000c00040000000200008001f00c0c080c044004040000000000c0c1704c000800000004000202020000800130080800000400040400020303040081300008000000c040804000000000804070000c000800c0c0444000000000c0c05040080000008000000000000000000070200c00000084c004400220002000e0101, (common4 ||| (sparsePacked 27 1867406048684665481339753884353152542196547126875808546642932353895780142413791233)), (common4 ||| (sparsePacked 4 951885221001)), (common4 ||| (sparsePacked 11 1277752132605447676861383567285256))]
def anchor4_12 : Nat := (sparsePacked 22 1684970855131787671444801090245481828846833701804049879142662934528)
def chunk4_12 : List Nat := [anchor4_12, (common4 ||| (sparsePacked 15 1404903327230185518481765318035124727358427137)), (common4 ||| (sparsePacked 12 1245827677628792517826479565705360392)), (anchor4_12 ^^^ (sparsePacked 72 5343098517936516569259953572996810887691846505918369361277897672472515652768283155018747407379449021951922720549427990448622827715338550874501664131331018206842754262970033285183540149432642721079394697613891745105928)), (common4 ||| (sparsePacked 4 1090870453256)), (common4 ||| (sparsePacked 33 2152972554655049128994029902927512687967223582447906570944070067935016456187140857354667321690461220)), (common4 ||| (sparsePacked 60 4084611986533128179845951382476635023168360410138506663692864409169564747457825200472703520674371080721233571663871885224842610644633835066956181717817792647114574187751706379437060)), (common4 ||| (sparsePacked 63 4385682624665509351810125738948163745016793553189813580486386418259282095220072397728488113377308525971223578323557473228553513966540699704058916963178018999653412481747132845230709829291025))]
def anchor4_13 : Nat := (sparsePacked 13 1360963089391226380843559508591048252416)
def chunk4_13 : List Nat := [anchor4_13, (common4 ||| (sparsePacked 23 1698395878381151836602510469601468021695276711826106648537158828234801)), (common4 ||| (sparsePacked 4 1081911816295)), (common4 ||| (sparsePacked 25 1802156345063204760807899610704983380778464462983777033417927303190259204100)), (common4 ||| (sparsePacked 28 1881841744352769214372982882623817678615905018197145564439225322166187352744521633794)), (common4 ||| (sparsePacked 23 1698423880889788169898352834842300095162136050059015465965845381939216)), (common4 ||| (sparsePacked 43 2729301695588580761082942774886035059108026812159653516428111173154961842701949226780934959179988826834373226354871477485393940482)), (anchor4_13 ^^^ (sparsePacked 27 1867436834255567891986330667892050906137158472681484176602020630520733993271314448))]
def anchor4_14 : Nat := (sparsePacked 14 1393753873255755735277998855814571862543360)
def chunk4_14 : List Nat := [anchor4_14, (common4 ||| (sparsePacked 7 1143553277714738797638)), (common4 ||| (sparsePacked 34 2204643933554199955525748347905534575569228373759548615427429015672676750068052624561996038149543837698)), (common4 ||| (sparsePacked 5 832693505966082)), (common4 ||| (sparsePacked 38 2423991705673166495627598458759813708375473521781537700816753037722842351092860799464475710616649437109611591110658)), (common4 ||| (sparsePacked 18 1508362861524936652086077355413722245804252904829294608)), (common4 ||| (sparsePacked 62 4283026102506601244474963135451588904202004681601294002559061969747707556153030741196316688120730995774003112866312191068183210204296565526473862272583256533154359361654287667443812811778)), (common4 ||| (sparsePacked 63 4385814479801969838444480053136113125935100289810344235235565590674395367537604336697200550635442106609849399455411124356954893929639233816219198734597270545790131725599783007854758333517826))]
def anchor4_15 : Nat := (sparsePacked 13 1361126790318816104300244193308962789376)
def chunk4_15 : List Nat := [anchor4_15, (common4 ||| (sparsePacked 43 2729262019321720826351989091352209464832186804154450179774026140125505420659114540960935702732306179470248172889018058047125209092)), (common4 ||| (sparsePacked 12 1287600737749834181226964088047936582)), (common4 ||| (sparsePacked 18 1526485800371965113150456187176067318042236540801849348)), (common4 ||| (sparsePacked 34 2204680232720328377094270725835336702816155478870075156008806883946302914071387385756735274278999574532)), (common4 ||| (sparsePacked 5 844139028817990)), (common4 ||| (sparsePacked 12 1287510564821447370379934892943284261)), (common4 ||| (sparsePacked 21 1619743135423985097852228384137973910959807267223308109317423105))]
def anchor4_16 : Nat := (sparsePacked 22 1684970737321119461019045333151299692223590907188576145796662042624)
def chunk4_16 : List Nat := [anchor4_16, (anchor4_16 ^^^ (sparsePacked 15 1337855308572248049699836140392835233429584904)), (anchor4_16 ^^^ (sparsePacked 11 1121678422484380856268536731942920)), (common4 ||| (sparsePacked 17 1473147911414332582014806694232664812473729749687366)), (anchor4_16 ^^^ (sparsePacked 24 1702923237521220920411109220317669373130799768773576889395254690392871944)), (common4 ||| (sparsePacked 33 2153008107147356165489139793482956050115004452021360788181328066457841218003032563932650875292502020)), (common4 ||| (sparsePacked 40 2541823303992898752377257610532915181479207780562183849136213895831984243320064983383481199930397760906688210432420779012)), (common4 ||| (sparsePacked 29 1958149445798650065239387141305247591789550903917842408772138565054602661467385078235137))]
def anchor4_17 : Nat := (sparsePacked 54 3599075902466068309759516415619665156544945229276542972708073630054010042273027990635717074615770825458974017216217487790618506206295535736382419002563687972093952)
def chunk4_17 : List Nat := [anchor4_17, (common4 ||| (sparsePacked 12 1257752685161992364801354145751686181)), (common4 ||| (sparsePacked 7 1117108749085789164563)), (common4 ||| (sparsePacked 10 1199486386176740689226224426037)), (common4 ||| (sparsePacked 18 1508349706490635511162948239038032291862353387157857329)), (common4 ||| (sparsePacked 17 1473147911534343484670514753826289665665462538633232)), (common4 ||| (sparsePacked 18 1508503461300982856832591861831453670694675540911082512)), (common4 ||| (sparsePacked 69 5056431167909243769931682418313178917670286228427951531749575611599776486760176454635911049016975362930400824152232027792295552816475839986157214953362356335484448974559523634541615477116278653448762721050625))]
def anchor4_18 : Nat := (sparsePacked 10 1267595989211252652400725505024)
def chunk4_18 : List Nat := [anchor4_18, (anchor4_18 ^^^ (sparsePacked 6 1111212955936003076)), (common4 ||| (sparsePacked 4 970941568001)), 0x8000c000cc00d0008000a0008c0005008000c0004c004800000000000000550000002000000000000000200000001100008000f0000000510000103000000111800080008c000000800000000c000b0080004000000044000000000008044d000080200000000000000000000002000000800070004400510000003200000105, (common4 ||| (sparsePacked 39 2482249346323192842358135769780326742330199402561280324867192801891846028198024670199971127684723765783958552147170312)), (common4 ||| (sparsePacked 19 1544659536943231678199000582756311887662048500949636386817)), (common4 ||| (sparsePacked 23 1698371214874570283632254753740967960447607692641335723933607196102658)), (common4 ||| (sparsePacked 18 1508456579046330402482673657462206928456828209776876581))]
def anchor4_19 : Nat := (sparsePacked 21 1645479350642777229728258494069470864128286962523416860435678208)
def chunk4_19 : List Nat := [anchor4_19, (common4 ||| (sparsePacked 9 1218445944134476051254618149)), (anchor4_19 ^^^ (sparsePacked 19 1543175025401587933440006514755779276671663051210446868481)), (common4 ||| (sparsePacked 7 1162010753662411090981)), (anchor4_19 ^^^ (sparsePacked 27 1861791844320937218963993889126649732623814013315490147742160715921766084388063233)), (common4 ||| (sparsePacked 4 773412104229)), (anchor4_19 ^^^ (sparsePacked 43 2685811979969664769468132632661356379065166352176544059947380683184498250255341771626109645746198638109487037161956584775516948481)), (common4 ||| (sparsePacked 4 363242727461))]
def anchor4_20 : Nat := (sparsePacked 22 1684990213787235685258126164462603737642525567013991864783383561216)
def chunk4_20 : List Nat := [anchor4_20, (common4 ||| (sparsePacked 23 1698423924352524848669750474459757067923459069630628766044191405937697)), (common4 ||| (sparsePacked 24 1739150669049681176939050062266992426285324451010716514297361942673658913)), (common4 ||| (sparsePacked 14 1371975884643746449297047173586528186287153)), (common4 ||| (sparsePacked 4 325622875173)), (common4 ||| (sparsePacked 10 1247765660033033536309572993061)), (anchor4_20 ^^^ (sparsePacked 35 2284469574433248559938384324832899041192941381861807759607493171056831852467340403685154872492135699976193)), (common4 ||| (sparsePacked 26 1823667037356449660759329238550361522321698206663849258122877366301276929823760))]
def anchor4_21 : Nat := (sparsePacked 10 1267605660617809342803731321856)
def chunk4_21 : List Nat := [anchor4_21, (common4 ||| (sparsePacked 34 2204680278771792004774494868331376128859305161210795112506043590308665619512992488163400598550777724930)), (common4 ||| (sparsePacked 5 673264226552834)), (common4 ||| (sparsePacked 15 1389527902554797861244841890310223275888765971)), (common4 ||| (sparsePacked 20 1529945345392416796101743013752519016804603049698655333280787)), (common4 ||| (sparsePacked 21 1614936592023044013173054868041054623501226870144780735928622099)), (common4 ||| (sparsePacked 15 1382558962250722337217077137543742850375633924)), (common4 ||| (sparsePacked 22 1632237525980985383578095285339292681600537110723495883264394021890))]
def anchor4_22 : Nat := (sparsePacked 29 1989232118433297957595776354565585546614932026288652790086527094457583241715246473151488)
def chunk4_22 : List Nat := [anchor4_22, (common4 ||| (sparsePacked 9 1199103112445784209868992531)), (common4 ||| (sparsePacked 5 1104880906809363)), (common4 ||| (sparsePacked 6 689648340965561363)), (common4 ||| (sparsePacked 4 583591787539)), (common4 ||| (sparsePacked 5 1104472838261764)), (common4 ||| (sparsePacked 20 1556524830952816337334441626710411206265800895727200728270849)), (common4 ||| (sparsePacked 23 1671411175132147660498971430504924830373648967735359023025820882979844))]
def anchor4_23 : Nat := (sparsePacked 10 1267436220764225065690065816576)
def chunk4_23 : List Nat := [anchor4_23, (common4 ||| (sparsePacked 20 1605344220341500739890005522361620410773517336706316974957569)), (anchor4_23 ^^^ (sparsePacked 3 503662600)), (common4 ||| (sparsePacked 10 1243934292908086628828949007364)), (common4 ||| (sparsePacked 16 1415663674806687415624564827728415350506919100453)), (common4 ||| (sparsePacked 12 1245826387911787363426864632583749651)), (common4 ||| (sparsePacked 13 1275745715152573991415020525646736588819)), (common4 ||| (sparsePacked 6 1131493671677532179))]
def anchor4_24 : Nat := (sparsePacked 12 1329203690976479393950036648548912128)
def chunk4_24 : List Nat := [anchor4_24, (common4 ||| (sparsePacked 6 852678150098799618)), (common4 ||| (sparsePacked 8 1206542267188533942814721)), (common4 ||| (sparsePacked 4 583591445523)), (anchor4_24 ^^^ (sparsePacked 43 2729301731782948475625658769017347489804648030401458671763381092977587214013458601003378202330216219132899760230164196545758502914)), (common4 ||| (sparsePacked 8 1133072446921784186437651)), (common4 ||| (sparsePacked 15 1403528625305070034055320529990347066571784211)), (common4 ||| (sparsePacked 9 1199113774900342447711223827))]
def anchor4_25 : Nat := (sparsePacked 18 1532448589902540781441072100933708902902485878053030912)
def chunk4_25 : List Nat := [anchor4_25, (anchor4_25 ^^^ (sparsePacked 7 753485446563163677697)), (anchor4_25 ^^^ (sparsePacked 17 955156278598982363599095144777359607351130601834498)), (common4 ||| (sparsePacked 4 1078222553107)), (common4 ||| (sparsePacked 7 1106650114315831532563)), (common4 ||| (sparsePacked 4 1079036155923)), (common4 ||| (sparsePacked 6 1116815191446722579)), (common4 ||| (sparsePacked 27 1867436834129501287282473274281663115583774501592888972342899391024330059156555777))]
def anchor4_26 : Nat := (sparsePacked 10 1267627586751318422641427106816)
def chunk4_26 : List Nat := [anchor4_26, (common4 ||| (sparsePacked 14 1306513814998548102082100577543094967225346)), (common4 ||| (sparsePacked 13 1350480026182734905984988838724848590852)), (common4 ||| (sparsePacked 10 1108789904269749586202059616260)), (common4 ||| (sparsePacked 11 1287917550692172222041104758878216)), (common4 ||| (sparsePacked 4 411522085900)), (common4 ||| (sparsePacked 41 2602700802022497398002792878779624795554843133319728596494378937954196367040456007089689508591316362704937785621855648882692)), (common4 ||| (sparsePacked 13 1318261395154484558062532863371522355204))]
def anchor4_27 : Nat := (sparsePacked 15 1427006322862728452666739287645702188722819072)
def chunk4_27 : List Nat := [anchor4_27, (common4 ||| (sparsePacked 5 562209253096460)), (anchor4_27 ^^^ (sparsePacked 43 2729177292835623634059112993936561610630317386817314732839540162558655676585145734430884259058422677885117096192383701912980063248)), (common4 ||| (sparsePacked 6 590533422041014276)), (common4 ||| (sparsePacked 4 549032315916)), (common4 ||| (sparsePacked 4 548863495180)), (common4 ||| (sparsePacked 8 1189962277999801939593226)), (common4 ||| (sparsePacked 10 950331239308460693164054814722))]
def anchor4_28 : Nat := (sparsePacked 20 1606888812580688411284585282164504218323699767915309168592896)
def chunk4_28 : List Nat := [anchor4_28, (common4 ||| (sparsePacked 13 1339528963224879927497352350676599971842)), (anchor4_28 ^^^ (sparsePacked 11 1257407740156989535126552880245887)), (anchor4_28 ^^^ (sparsePacked 9 1199113774771684385377924223)), (anchor4_28 ^^^ (sparsePacked 20 1581755885571619111282515126819726224781026500996929326990355)), (anchor4_28 ^^^ (sparsePacked 9 1199102980708478890172003365)), (common4 ||| (sparsePacked 9 1160283968740781339342556170)), (common4 ||| (sparsePacked 26 1850850026070265745153970894391082780081530601551811574198681782673106124414977))]
def anchor4_29 : Nat := (sparsePacked 18 1532425205854042741671049785456072038899971477404124160)
def chunk4_29 : List Nat := [anchor4_29, (anchor4_29 ^^^ (sparsePacked 20 1556647574634816662517738366756899979093225672649500366298139)), (anchor4_29 ^^^ (sparsePacked 11 1277732170489618170503684837998611)), (common4 ||| (sparsePacked 4 1089712974857)), (common4 ||| (sparsePacked 5 984858117827593)), (anchor4_29 ^^^ (sparsePacked 6 1098684058725121043)), (anchor4_29 ^^^ (sparsePacked 6 1098684058725172294)), (anchor4_29 ^^^ (sparsePacked 22 1658617119921044802774533964826037262218189585659945293594143798309))]
def anchor4_30 : Nat := (sparsePacked 11 1298064167041865123116245782110208)
def chunk4_30 : List Nat := [anchor4_30, (anchor4_30 ^^^ (sparsePacked 3 549726345)), (common4 ||| (sparsePacked 36 2330122814702003039748078394199868482305958989726173322715289954596908227327270872731868435986780721388735496)), (anchor4_30 ^^^ (sparsePacked 2 925823)), (anchor4_30 ^^^ (sparsePacked 11 1287893318265739180086557500529683)), (common4 ||| (sparsePacked 6 1009382607859772424)), (common4 ||| (sparsePacked 4 657679580168)), (anchor4_30 ^^^ (sparsePacked 24 1752989441154906158179994784152490790912724389218121121214052084160154628))]
def anchor4_31 : Nat := (sparsePacked 14 1393775077072011021811862595027550946205696)
def chunk4_31 : List Nat := [anchor4_31, (common4 ||| (sparsePacked 5 1116367370714120)), (common4 ||| (sparsePacked 9 1179770961678265961222896648)), (common4 ||| (sparsePacked 4 951479041032)), (common4 ||| (sparsePacked 12 1287608372260094923784836060410839048)), (common4 ||| (sparsePacked 7 1171079725020454330369)), (common4 ||| (sparsePacked 4 1090126892040)), (common4 ||| (sparsePacked 10 1265169877288909233735340134402))]
def anchor4_32 : Nat := (sparsePacked 17 1496524779017992974604625292934350617653402960660480)
def chunk4_32 : List Nat := [anchor4_32, (common4 ||| (sparsePacked 40 2577196532238399026998239032345659259489812890519330306769556073642820089362087343775090170969270785989418176193119653890)), (anchor4_32 ^^^ (sparsePacked 17 1473140744589928721775327954863771108386437858434087)), (common4 ||| (sparsePacked 4 1093001075718)), (common4 ||| (sparsePacked 5 1065357922065414)), (common4 ||| (sparsePacked 8 1132979720908062472542210)), (common4 ||| (sparsePacked 4 1030153624582)), (anchor4_32 ^^^ (sparsePacked 12 1287642598504726818001717497879878660))]
def anchor4_33 : Nat := (sparsePacked 13 1361087704515857813074670132844175561728)
def chunk4_33 : List Nat := [anchor4_33, (common4 ||| (sparsePacked 7 1143280716214380269569)), (common4 ||| (sparsePacked 11 1277752036035860893882750266773505)), (common4 ||| (sparsePacked 16 1455785633935824357100815090473948519467003678721)), (common4 ||| (sparsePacked 4 1094108404741)), (common4 ||| (sparsePacked 30 2005145053516600594392829749352295295143912751860894229002155827665271947703470527356080129)), (common4 ||| (sparsePacked 13 1318427815276742039909157769730686193665)), (common4 ||| (sparsePacked 4 1064719965189))]
def anchor4_34 : Nat := (sparsePacked 12 1329187211440986182955482900077745152)
def chunk4_34 : List Nat := [anchor4_34, (common4 ||| (sparsePacked 4 1064357157893)), (common4 ||| (sparsePacked 32 2102546957722750752427358357302212544874881322685500954615332209952369596249963886809121482084353)), (common4 ||| (sparsePacked 4 1064169406469)), (common4 ||| (sparsePacked 4 971212487684)), (common4 ||| (sparsePacked 6 1008524428713556996)), (common4 ||| (sparsePacked 27 1889697891708655952808368987606476037756100671786792098780479171955012843434151938)), (common4 ||| (sparsePacked 4 563164380164))]
def anchor4_35 : Nat := (sparsePacked 13 1360974772160734216844586854402160070656)
def chunk4_35 : List Nat := [anchor4_35, (common4 ||| (sparsePacked 5 1121373815608324)), (common4 ||| (sparsePacked 6 1134766213351642116)), (common4 ||| (sparsePacked 11 1216430290107860064904125792424964)), (common4 ||| (sparsePacked 4 445788492804)), (common4 ||| (sparsePacked 17 1473147799900926839440611710294253141503370839724033)), (common4 ||| (sparsePacked 6 467325466906217476)), (common4 ||| (sparsePacked 4 1078075608068))]
def anchor4_36 : Nat := (sparsePacked 37 2404905306775703785379306059176644382182018151163287075259165420337663261203527186070180568165323103014240650240)
def chunk4_36 : List Nat := [anchor4_36, (common4 ||| (sparsePacked 8 1189832731420568486676481)), (common4 ||| (sparsePacked 13 1339778638906484696067980175419116619777)), (common4 ||| (sparsePacked 19 1544659371633795296098936329268573624071437419270036785153)), (common4 ||| (sparsePacked 43 2729299041066028507336712420099834789683263897529037081686922002332716575582207351828091971572021277247531483475569298705740728321)), (common4 ||| (sparsePacked 44 2794764278696311392446003354945377912999049098740854737662688493570146920771100887276826467833473949205132339994259489620415183063041)), (common4 ||| (sparsePacked 10 1247804816580004589761702415363)), (common4 ||| (sparsePacked 10 1247533752743908177960864058369))]
def anchor4_37 : Nat := (sparsePacked 19 1569251394884850719524609040189396720240609294236937880576)
def chunk4_37 : List Nat := [anchor4_37, (anchor4_37 ^^^ (sparsePacked 16 1347120593215152413923398142426367142909577284624)), (common4 ||| (sparsePacked 4 738302633986)), (common4 ||| (sparsePacked 5 755725544475650)), (common4 ||| (sparsePacked 7 792647337835473423362)), (common4 ||| (sparsePacked 5 994696245582850)), (common4 ||| (sparsePacked 7 792746319096650419202)), (common4 ||| (sparsePacked 4 738013026306))]
def anchor4_38 : Nat := (sparsePacked 17 1496531757649785335052573910232960174473630596466688)
def chunk4_38 : List Nat := [anchor4_38, (common4 ||| (sparsePacked 4 737806456834)), (common4 ||| (sparsePacked 5 1122748548027394)), (common4 ||| (sparsePacked 4 1096569361410)), (common4 ||| (sparsePacked 9 1235484260959642014561881090)), (common4 ||| (sparsePacked 20 1603774925478506965519935360999136376201227379615166624713730)), (common4 ||| (sparsePacked 5 1104647870761986)), (common4 ||| (sparsePacked 10 1227881587183585293460358319106))]
def anchor4_39 : Nat := (sparsePacked 10 1267647973021496031819269670912)
def chunk4_39 : List Nat := [anchor4_39, (anchor4_39 ^^^ (sparsePacked 2 346149)), (common4 ||| (sparsePacked 5 1124610486586369)), (common4 ||| (sparsePacked 5 994868114527233)), (common4 ||| (sparsePacked 8 1057651943209819679247361)), (common4 ||| (sparsePacked 31 2053298383906536364233553352400223936096296312195674595596592324261222591053455351261290336257)), (common4 ||| (sparsePacked 5 931943622396929)), (common4 ||| (sparsePacked 5 576680033817601))]
def anchor4_40 : Nat := (sparsePacked 12 1329003202600964901177118189843121152)
def chunk4_40 : List Nat := [anchor4_40, (common4 ||| (sparsePacked 4 813101622273)), (common4 ||| (sparsePacked 8 1165040726669122482508801)), (common4 ||| (sparsePacked 4 909644014593)), (common4 ||| (sparsePacked 4 909603052545)), (common4 ||| (sparsePacked 4 1097507870721)), (common4 ||| (sparsePacked 10 1180684826575627383007405446145)), (common4 ||| (sparsePacked 4 1098252325889))]
def anchor4_41 : Nat := (sparsePacked 10 1267437619929109472488513864704)
def chunk4_41 : List Nat := [anchor4_41, (common4 ||| (sparsePacked 8 1171072966511262923002881)), (anchor4_41 ^^^ (sparsePacked 2 627026)), (common4 ||| (sparsePacked 14 1350155194993931056055500376999839581359105)), (common4 ||| (sparsePacked 4 1097643103233)), (common4 ||| (sparsePacked 4 325622731777)), (anchor4_41 ^^^ (sparsePacked 2 626864)), (common4 ||| (sparsePacked 31 2053294405322608872660820999789791561042186446646210308423294503823169357757299003367186499585))]
def anchor4_42 : Nat := (sparsePacked 10 1267506530067121680003766420480)
def chunk4_42 : List Nat := [anchor4_42, (anchor4_42 ^^^ (sparsePacked 47 3045558871258297818283015140387190135560806531236254393903044316514838897139122614725313048352222874958204395967912085327341390486181445144594)), (common4 ||| (sparsePacked 4 813101501441)), (common4 ||| (sparsePacked 4 1097549761537)), (anchor4_42 ^^^ (sparsePacked 2 925872)), (common4 ||| (sparsePacked 4 1023349378049))]
def layer4 : List Nat := chunk4_0 ++ chunk4_1 ++ chunk4_2 ++ chunk4_3 ++ chunk4_4 ++ chunk4_5 ++ chunk4_6 ++ chunk4_7 ++ chunk4_8 ++ chunk4_9 ++ chunk4_10 ++ chunk4_11 ++ chunk4_12 ++ chunk4_13 ++ chunk4_14 ++ chunk4_15 ++ chunk4_16 ++ chunk4_17 ++ chunk4_18 ++ chunk4_19 ++ chunk4_20 ++ chunk4_21 ++ chunk4_22 ++ chunk4_23 ++ chunk4_24 ++ chunk4_25 ++ chunk4_26 ++ chunk4_27 ++ chunk4_28 ++ chunk4_29 ++ chunk4_30 ++ chunk4_31 ++ chunk4_32 ++ chunk4_33 ++ chunk4_34 ++ chunk4_35 ++ chunk4_36 ++ chunk4_37 ++ chunk4_38 ++ chunk4_39 ++ chunk4_40 ++ chunk4_41 ++ chunk4_42

def common5 : Nat := (sparsePacked 6 1152726527481338880)
def anchor5_0 : Nat := 0x8000f1008800f100aa00b3008800df008000f010c00070008000f00080005500a0a0700080007000a22232002800330080a05070400050502080303080007110888a7080880418048a0a10008a080f00808c0080800c4444888004018c0c050180aa0080008800400aaa222a0a0a030708a800f000cc00f500aa00b3088e0555
def chunk5_0 : List Nat := [anchor5_0, 0xe000b0008000c0008800200008000700804080004000c0000000000000000100a0a0a00000000000200020200000030000a0003000001050000020210000000180000000800000008800200008000f00808000000004c0040000000008040d058000000000000000000020000000030000a00000000400400002203100090317, 0x8000f00080000000800090008000000080000000c000500000008000400040008000a000800000008000300000000000808020100000500000002010000050008000000008000000880200008800010000800000040c444500000000080445058080008000000200002220020002020200800000000d004100822022000d1115, 0x8080800080000000800080000000010080008000c000c00080008000400040008000a0000000000080002000000020008080001000005000000020100000300088880000080000008802800008080901808400000404440500000000080c4c058080808000000201002220220003020300880000008d00410082202200091313, 0xa800f100ec80ff00ac80ff00ac80ff00e8c0fc40ec40f550a800f700ec00ff00a8a0f3f0afa4f7f0aaa2fff02ba87ff4a0b0f0f0a8aaf576aaaaf1f67aaa7f7ee88af8e82c885f482aaa7faa0eae5f4ea8c8f4f80d8c75442aaa5ff00fce5f5e20aa70fb2aaa57f52aae3fff0eaa1fff20fa70f908ee55f72aae37f70efe055f, 0x80008100800080008000a10080008100c00040004000c00000000000000050008000a0000000000020002000000020000080101000004010000010100000100080800000880000000800000008082800008000000084404000000000000c140400000000000000000003200308032a0300810091008540c10089002100850011, 0x8080f000cf4cdf00aa02b2008f005f00c8c0e8c0cd04df44020022004d0c5f04e0b0a0108400e000a222b22088003f0080d03070404c545420a030b0400873118888a0828d04c9048a02a8008e040f0480cc20844dcc454c008020800d0c0f0c808a80a2880c88c022aa22a20a0a2f0f80e000b008cc44dc20aa20ba089e033f, 0xa888a800a8008000aa00a800a200a00088c0c040c40044408000000040005501a8a2a82080008000aa22aa20a000a0008880507100005451a002201111815551a8880008a8880000a808a802aa082b0008ac0081048d544508ae00a15ddf5555888a008200800200aa2a22220a0a2a0208ab00eb008d44d500ab20ab19df1557]
def anchor5_1 : Nat := 0x80808000840040008000a00080000000800000008000c04080000000800000008000200080000000a00020208000200080800010000040008000a0008000b000088c000108040001080400000808020100840000040c000500000001000c040500000000000000000002002300020203008800010088004100800021008c0137
def chunk5_1 : List Nat := [anchor5_1, 0xc000fbd0ed00fdc4ffc0ff90ff0cff08dcf0f1d0ccccdcd4fbc8fff8ffccff7eee00f8b0cc80ffa0fbb0ff30ff3aff12c4f0f0f0ccfcddf4fbfa7bf4fffefffe4ccc7d884ccc5dcc2baa3f2a0f0e4f1e4cdc0cfc4cdc4cdc6eee3ffe4fde0fff6ce87ab84ccc7fcc2aaa3b220f0e3f1e48fc15fc4fcc5dfc23fe1fff0ffe0f0f, 0x8888c0008000c000800080008800010080004000c00040000000000000000100a02020000000200020202020800031008000201000005010000000100000101088880000880040000000000008080100808000000c8c4444000000000c0c04048000000000000000000020028802020080880070000d405400000030080f1115, 0x8000f910ec80ff00aa2aff02ef007f10c8d4f8d0dccc7d5442d27b525f4c5f44e880f832ec80ff02aa2a3a22aa227f02d0f6f0f2d4dc5fff22f272f271dc77ff88aaf08aec4eff0caa227b006f8e7f00c0ce78e4ccce5dde4cee7ee75ddc7ffda2aab2e2aaeeffd6aaba2bba2aae3f1ec8fe70f25cde57fd00fe33ff5dde5555, 0xa0a0b010c000c000aa02200080000000c0c08010c040d05000000000000001008020a01080008000a00222208000200180c080108000d00080002001000010118000000080000000080200010a090601808000000000400000000001080104018080000000000000020322030a0b220300a0000000044050000b002108091517, 0xf000f010a400f100f000f1000b000f00f000f010e040f4008000200000005101d000b01080008000f000700000003300809080708000d0502000301000007011f800b0008a000a000a0020000e000f00800000a00800180f000000200a0e0c0bf080b08008000281020a32020f0a0b0f80f000f0008e50df00aa0032080e070f, 0x8000c000cc00c000af02bb028f00ff00c000d050c44450500303230251015501800080008000c000aa022b02a00033009000d050d01050502002211150017111888c8888888c8c048a0200000b0c2f0188cc0088cccc444400810021440d550588888080888c80802a2a22220a0e2b0b089800d008dc40d400ab00a3008f00ff, 0x8800f100c000c1008200b10080000100c0004000c000540000000000400051008000200080000000a000300000002000800020000000400000002000000070008008800088000000880088000800090180840000000c4041808000000c840500808000800000000002aa2223020a020b8080009100cc004100aa00ab009e4515]
def anchor5_2 : Nat := 0xcc00cc00c400c0008000b10088009f00c0c0c0c0c4004440800080004c0c5704e0a2a02000004000a02222200800330080800030400040508020303040083300888c80008c0c0844880888008c0c2f0080c480804c8c4444080400004c0c5d048082008008000000a2aa22a20a0a2f0b00e800b108cc40c500ab00ab081f033b
def chunk5_2 : List Nat := [anchor5_2, 0x8888e8888888c480aa8aff80aa88ff00aa8840c0808044c4aa007f04aa007714aaaaf0e0a0a0f0e0abaabbaaabaa7f73eaea70f0e0e454d53bb3377733b37757aa88c8888888cc88aa8a3b1c8a8a7f1ccc884ccc4ccc4ccc0a8c26840a8c574caaaa2aeba8ae2affaaaa2aabaaae3bff48ee5dff48ee5ddf2abf37ff3bbf5555, 0xc000f0008000500082003000890001008000c000c000500080000000000051008000b000000000008000300080003100808020b0008040500000b010000050100000000008000000020000000c000100000c000000040005000000000c0400000000000000000000000000000002000100c000f000cc005400800030000c0003, 0xc0c0f0d0dcc47c04f888f8807f0f7f05f0d0f0f0cccc7454e8e8f8f07f4f7f57f0f0f0f0fcf87454e8a8f0b07f2f7f37e0f0f0f070fc747cf0f870f25fff773fe0c0f000cc0c5c04eaaafe224f0f5f05c0d0d0f04ccc4cdceeea69b24ddf5f1fe0f0f0f04eee77d6aaaa3bfe2fff7fffe0f0f0f04dfc67fca3fe3bfe5fff3333, 0xa800800080000000aa02a000800000008000c0000000440000000000800041008000800000000000a002a20000000001800000000000400000000000800051008000000080000000080200008a000000808000000004400000000000080144018080000000000000020202020a0a02008088000000004054000a002008095155, (common5 ||| (sparsePacked 43 2761796562780347346180460201319956187519609766075538880276545170538209362476423335134993389815481821565437175412893541332448980998)), 0xf000b0004d044500a000a0000d00070180c08000400455018000800005004500a080200000000001a000b0000300010180c00080000140018000a000000111018000800008000601800080000f000f0180808000044f4415800080000c05050580800000080100018000a0000a01230180800080000500510080a080080b071f, (common5 ||| (sparsePacked 42 2665165621271037335554859907870335790648159368519402082810244032516544250121089217812611132053365217549758488432555165332021252))]
def anchor5_3 : Nat := 0xa800b0008000c000aa0022008800090080000000400440040000000000040104a000a00000000000a200220000002300008080004044c014000000000000100188808080880088000a0000000a00090000880080c04c044500000000040c01058088808088088800002a0222000002020080008000cc00c5002a0022000e0115
def chunk5_3 : List Nat := [anchor5_3, (common5 ||| (sparsePacked 43 2729261949555548462638057021556623222837251463632913496906134803056155316892861248358434264269965782045509894719107996439524937730)), 0xaa008000c400c100aa00a2008b0065008000c000c000c000020080000300d500a000a00000000000a0022203000021010000005000004050000020010000110188000000800000008800a0008a00090080008000800040008000800008004d00008a008000800040000220020002020100a200c0008040d500a22023008b1077, 0x88888000cc00c0008000a000880051008000c000c40444000000200000005100a0a080000000c000a000202000003101808080500000401000002010000010018888800088008000880000000c0809018080800080444004008000000c0c0c058080800080008000800a202208030a0300a8009000c440d4008a0020080f5551, 0xcc00e800ec00dc00ee00a2008d00af00ccc4cc44cc44cc440047000541055505a800a2008000e000a200b3002a003b0010dc50f540c550d51099307770837157cc008000ec008800ce00a800ce008f00c0cc408444cc44cc00cd00054ccd4d4d8880a2808800aa00220020022c022b0000dc00f700cd44ff008b20b7009d033f, 0xc000c000cc04dd00ae00b300cc00ff0040c4405048445c444040405041005500a080a0808400e000a200a3202d00b90020f070d050c0545000b010b050405551880888808c00cf08aaa0aa08cf00ff0a00cc088844cc444500c8288a44445455a2a0a2a08a08aa8a82aaaaaaae0aab2a00c420f044cc55d722aa22ba517f1333, 0x8000f000c00070000000300008001f00c0c0f0c0c4007040000030000c0c1704c080b00080004000202030000800130080805030400050500020303040081310808030000c041804080000000804070000c000800c0cc444000000000c0c05040080000008000000000a00080802070200c00070884c0074002a0032000f0105, 0xa000f000c00001008000b000800005008000c000c0005000800080000000c100a0b0a0b000200000a0a0b0b000002001a0b090300010505180003030000030118000800008000000880080000800090080008000000040008000800008004d0000a0000000000000002a2023080b0a0b00a000910089004100aa00b3080b0f07]
def anchor5_4 : Nat := 0xa000c000cc00d0008000a0008c009d008040c000cc00c800800080008000d50020b2309000230001200020300009310f009000f000114051000030300008111f800880008c048800880080008c008f008080c000cc04c40480008000cc0ccd04008220800001000100a220220003020300a000f0004f005f00a220b2000d070f
def chunk5_4 : List Nat := [anchor5_4, 0x8000a0004d006500aa02a0804d005700c0c0d04045444440c000e04049014141a0a0a0a005000100a0a2a0a022206700a0b0f0f050005050a0b0a0b011105055a8888088090c49008a2aa80a0c0a4f00888880884c4c4c45888aa8aa0d0d5d05a0a080800aaa0a0a2aaaaaaa0a0a0b0aa0e2a0b20f5f575faaaaa2b20b4f5555, 0xe000f0008400c100830021008b0075008000c0008000d4008000e0008000f1008000a0008000e0008000b0008000f1008000b0308000f01080002010800071108888000508880044088800010c88053300800001008800450080040008890533008000010080004100880003088a023100c800f1008c00f3008a0031088d00f7, 0xcc00310080004100800021008000010180000000c000400080000000800040018000000000000000800020008000200180000000000040008000200080007001888800008800000080000000880800018080000080044044800000008884040180000000000000008000200088000201808800008084404180802000888c3333, 0xa0a0e0e0a8a071d0a8a0a0a08a807f10a0a0f0f080805050a080703080007550a0a270b280a07010a0a230a228007330a0a270f280805050a0a2303220807170a8a8f888888840548a8a3eab8a8a5f5fa8a8a01080885454880a25238888475d88aa2000888840548aaa23a30a8a3f57a8aa20f804ed505588a225bf088f1717, 0xa0a0a0008000c0008200a00080008000808080108000d0508000800000004000a0a0a00080008000a000a0208000000080808010404050100000201000005010888a00008c0408000802000008080c01808000000c044404000000000c0c0c0580828082000400000002002208020a0100ac00a00005005100a200a300090555, 0xc8c08000c400c000800000008000000080408000c400c000000000000000000080000000000000002002200000002000000000000000000000022011000010018008800088040000800000008800080000840000004400040080000008040c04808080008000800000232023000322030080008000c400c40003002300092333, 0x8000c080cc84cc002b822b003f003f00e0d4d050c4c4d4c46ac0757009001700a0b8b8b0aca0f5702aa23b30280a3b12c0f0f0f4c0f0d4f0201b2337100b3717888c8888888cc8082b8a2a8a2f082f0ac8ccd08cc0ccd4cc2e8c2f2c0f0c1f0ea8a8a2aa848ca2aa2aaa2a2a2a0a2f2ac8ece0f6c4dcd4fe2b3f333f1f3f071f]
def anchor5_5 : Nat := 0xa000f000c800f000ab02bb008b005f00c010f010c000740082007000c2005500a0a0f0a080207000aaa23ba028001301a0b050700000505020801031000051118080f00088001000880a98000b080f008080000000404400080004000c00050180a00080008000400aaa222a0a0a0b0e00a000f000c040f000aa00bb001a0335
def chunk5_5 : List Nat := [anchor5_5, 0x8080f000cc04dc00a000b000cc004f01d0c0d010cc044c408000c0004c005d13a0a0b0302a182318a02230303b09330d90f030f030d8517720b030b01099717580009000cc04cc00800098004d044f018080d080cccc4c448080d0204c0d4d07a080a0b008880208a0b220b20faf232fa0f020f000dc515520b230f20bbd1177, 0xaa00a00080008000aa00a2008800110000000000400455050000000011044104a000a00000000000a000a2000000a300008000000044400500000000000051018000800088008800820000008a0088000080000040444044000000000405440580008000880088008000a0008800a20000880080004c0045008000a0000d1155, (common5 ||| (sparsePacked 48 3118688044639374679030103369288074839008483309743702719622907604724761418351991303844758033916460107479987262080338101835416082754293051568427009)), 0x8000f0004d0045008200a20009000100c00080004100450000008000410051008022800000010001a002a0000000010100808010000140110000a0000000100180008000080000008800880008000b008000800004044004800080000c044504808200820000000182aaa2a20a0b0a0b008000800045004100aaa0aa001b005f, 0x80008000c000c0008000200008000f00c040c000c000c00000000000000055008000a00080008000a00020002000230080008000800040002000200000007100800e000008080000080a000008040d0080cc8004000d000500000000084d0c01008a000000000080000b20020a330b1900840080008c00c100aa0020001f005f]
def layer5 : List Nat := chunk5_0 ++ chunk5_1 ++ chunk5_2 ++ chunk5_3 ++ chunk5_4 ++ chunk5_5

def common6 : Nat := (sparsePacked 26 1852616778124664061188842720854685529586373001919732913878542056709680905865216)
def anchor6_0 : Nat := 0xaaaafffafffefffeafaafffefffefffffafefbfafffefffefbfbfffffffffffffafafbfafffefffafaaafffafffffffffafafbfafffef7fefafafffffffffffffeeefffefffefffefeafffffffffffffeffefffeffffffffafafffffefffffffefeefffefffefffeafafffffffffffffeffefffeffffffffafffffffffff7fff
def chunk6_0 : List Nat := [anchor6_0, (anchor6_0 ^^^ (sparsePacked 73 5642496079679165801291328001084994385650967039287853557744940123317031691639513577562231133933167851295111994908103622214054971924620495357695936674513921799533053663468945569214112200699157407813974504063713061279692860)), 0xeaa8fffbffeeffffffeeffffffeefffffffefffdfffefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffffefffffffefffffffefffffffeffffffeefffffffefffffffefffffffefffffffefffffffefffffffefffffefefffffffefffffffefffffffefffffefefffffffefffffffefffffffe7fff, 0xe280f000cc04dc00a000b000cc00df01d0c0d010cc04cc408000c000cc00dd13a0b2b0b02a3b2319a02230303b09330f90f030f030d9517720b030b01099717f80089000cc05cc0188009800cd04cf018080d080cccdcc458080d020cc0dcd07a082a0b008890209a0b220b20faf232fa0f020f000df515f20b230f20bbd177f, 0xfe00e800ec00dc00ee00a2008d00af00ccc4cc44cc44cc440047000541055505a800a2008000e000a200b3002a003b0110dc50f540c550d51099307770837157cc008000ec008800ce00a800ce008f00c0cc408444cc44cc00cd00054ccd4d4d8880a2808800aa00220020032c032b0100dc00f700cd44ff008b20b7009d033f, 0xee88fffeffeefffefffefffefffefffefffefbfedffefffefffefffefffefffefffefcfefcfaffeefffebbbefffeff7bfffefffef7fd5ffffff77ffff7fff7ffaeeeff9eefeefffefffefb5cffdeffbfdffeffeeffffdfffdfeffeeffffdfffdffffbfeffffffffffffbebbbffffffffdfffffffffffffffffffffffffff7fff, 0xfcc0fbd0ed84ffc5ffeaff92ff8cff19fcf4fdd0fcccfdd4fbdafffaffccff7ffeb0fbf2efa4fff3fbbafff2ffbafff7f4f6f0f2fcfefffffbfafbf6fffffffffceefdeaeecfffcdabaaffaaefafff5fecdefcfdcddf7ddfeeeeffffdfdf7ffffeeafafbeeefffffaabebfffafafbfffe8fe75ffdfff5fffabfe3fffdfff7f7f, 0xf0f0fff0fffcfffefffafff2fffffffffcfcfdf0fdfefffffbfbfffbfffffffffefafafafffefffefbfafffbfffffffff6fef2fefffffffffbfbfbfffffffffffefefdfaffdeffdcfffafffefffffffffcfefcfcddfefffffefffffffffffffffefafafafffefffefafafbfefffffffffafef7fefffffffffbffffffdfff7fff]
def anchor6_1 : Nat := 0xc044fbd0ed80ffc4ffeaff92ff0cff18dcf4f9d0dcccfdd4fbdafffaffccff7eeea0f8b2ec80ffa2fbbaff32ff3aff12d4f6f0f2dcfcdffffbfa7bf6fffeffffcceefd8aecceffccabaa7f2aef8e7f1eccdffcfcccdf5ddfeeee7fffdfdf7fffeeeafafaeeeeffdeaabb3bba2fbf3f1fc8fe75fe5fde5ffd23fe3fff5fff5f5f
def chunk6_1 : List Nat := [anchor6_1, 0xf000f010ec00f100fb02fb008b005f00f010f010e041f40082007000c2005501f0a0f0b08020f000faa27ba028003301a0b0d0708001d0502080303100007111f880f0008a001a008a0ab8000f080f00808000a008405c0f080004200e0e0d0bf0a0b080088002c10aaa322a0f0a0b0f80f100f000ce50ff00aa00bb081e073f, 0xccccfd98efccff80aaaaff83ef88ff11fadcf8d0ddccffd4ead2ff57ff4c7f57eabaf8f2eeb8fffbababbbbbbbab7f7ffafef0f2f4fc5fffbbf377f7f3ff77ffaaaef88aedceffccaaaafb1def8e7f1dcccefceccdce5ddeceeefee7dfdd7fffaaaabafbaaeeffffaabb2bbbafaf3fffe8fe7dffdcfe5fffaaff37ffffff777f, 0xff00ffd0ff80ffe4ffc0ff90ff8cff28fcf0fdd0fcdcfff4fbd8fff8ffdcff7eeea2fbf0efa4fff0fbb2fff0ffbafff6fcf0f1f0fcfefff6fbfafbf6fffefffeeecfffffecefffefefefffffcfffffffecdffdff4dfffffd6efffffe4fffffffecef7aff6eeeffffaaefbfff8fffffff68ffffffcfffffff2bff3fff8fff6fff, 0x8002f910ec80ff00aa2aff02ef007f10c8d4f8d0dccc7d5442d27b525f4c5f44e880f832ec80ff02aa2a3a22aa227f02d0f6f0f2d4dc5fff22f272f271dc77ff88aaf08aec4eff0caa227b006f8e7f00c0ce78e4ccce5dde4cee7ee75ddc7ffda2aab2e2aaeeffd6aaba2bba2aae3f1ec8fe70f25cde57fd00fe33ff5dde5555, 0xccccffd8ff8cffc4ffeaff9aff0eff18ffffffffffffffffffffffffffffffffffbaffbaffaafff2ffbaffbaffbaff12fffffffffffffffffffffffffffffffffeeeff8effceffccffaaffaaff8eff1edcffffffffffffffffffffffdfffffffffeefffeffeefffefffefffefffefffefdffffffdffffffffbffffffffff7fff, 0xa0a0e0e0a8a071d1a8a0a0a08a807f10a0a0f0f080805050a080703080007550a0a270b280a07011a0a230a228007330a0a270f280805050a0a2303220807170a8a8f888888840548a8a3eab8a8a5f5fa8a8a01080885454880a25238888475d88aa2000888840548aaa23a30a8a3f57a8aa20f804ed505588a225bf088f1717, 0xe8e0e0e0a8a071d0a8a0a0a08a807f10a0a0f0f080805051a080703080007550a0a270b280a07010a0a230a328007330a0a270f380805051a0a2303220807170a8a8f888888840548a8a3eab8a8a5f5fa8a8a01180885454880a25238888475d88aa2000888840548aaa23a30a8a3f57a8aa20f804ed505588a225bf088f1717]
def anchor6_2 : Nat := 0xa888a800a8008000aa00a800a200a00088c0c040c40044408000000040005501a8a2a82080008000aa22aa20a000a0008880507100005451a002201111815551a8880008a8880001a808a802aa082b0108ac0081048d544508ae00a15ddf5555888a008200800200aa2a22220a0b2a0208ab00eb008d44d500ab20ab19df1557
def chunk6_2 : List Nat := [anchor6_2, 0xf800f010a400f100fb02f1008b007f00f000f010e040f4008000e0008000f101d000b0108000e000f002f2008000f3018090b0708000f051a000301180007111f888b0058a880a440a8a20018e880f33808000a1088c584f008004200a8f4d3bf080b081088002c1028a32030f8a0b3f80f800f1008e50ff00aa0033088f57ff, 0xf030f010e400f100f000f1008b000f00f000f010e040f4008000a0000000d101f0b0b0b080208000f0a0f0b000003301a0b090708010d051a000303000007011f800b0008a000a008a00a0000e000f00800080a00800580f800080200a0e4d0bf0a0b08008000281022a32230f0b0b0f80f000f1008f50df00aa00b3080f0f0f, 0xccccf0d0dfcdff05fa8afa80ff0f7f05f8d0f8f0cdcdff55eae8faf07f4f7f57f0f2f0f0fff9f75deaaaf2b0ff2f7f3ff0f0f0f070fd757ff0f8f0f25fff777fe8c8f08acd0ddd05eaaafe2acf0f5f05c8dcf0fccdcd4dddeeeaf9ba4ddf5f1fe0faf0f2ceefffdfaababbfe2fff7fffe0faf0f24fff77ffabfebbfe5fff777f, 0xf000f010a400f100f000f1010b000f00f000f010e040f4008000200100005101d000b01080008000f000700000003300809080708000d0502000301000007011f800b0008a000a000a0020000e000f00800000a00800180f000000200a0e0c0bf080b08008000281020a32020f0a0b0f80f000f0008e50df00aa0032080e070f, 0xcc88ffd0ed04fdc4ffc0ff90ff0cff08dcf4f1d0ccccdcd5fbc8fff8ffccff7eeea2f8b0cc81ffa0fbb2ff30ff3aff13e4f0f0f1dcfcddf4fbfa7bf4fffeffffccccfd88ccccdfccabaabf2acf0eff1fccdc8cfcccdc4cdd6eee3ffe4fde5fffeeeafab8ceccffceaaaabbaaaf0fbf3f48fc35fd4fcc5dff23ff3fff5fff5f7f, 0xe0a0f0e0aca0f1d0aba0a1a08b80ff10a0a0f0f08080d450a080f0308000f550a0a2f0b280a0f010a0a2b0a2a800f330a0a2f0f2c0c0f050a0a2b032a080f170a8aff88d8c8d48558a8e3eab8e8a5f7fa8ada0118c8c5455888a25238c8d4f7f88aba083888d40558aab23a30a8b3f77a8ef20f904ed50f788ab25bf088f17f7, 0xa802f100ec80ff00ae80ff00ac80ff00e8c0fc40ec40f550a800f700ec00ff00a8a0f3f0afa4f7f0aaa2fff02ba87ff4a0b0f0f0a8aaf576aaaaf1f67aaa7f7ee88af8e8ac885f48aaaaffaa0eae5f4fa8ccf4f80d8c7545aaaa5ff00fce5f5ea0aa70fb2aaa57f52aae3fff0eaa1fffa0fa70f908ee55f72aae37ff0efe455f]
def anchor6_3 : Nat := 0xaaaafbbaffaeff88abaaffaaffaaffbafffefffffffefdd5fffefffffffefff7aaaafbfaafaafffaabaabbaaabaafffbfffffffffffffdf7ffffffffffffffffafaaebaaafaeffaeafaabbbeffaaffbefffefffffffffdfffffeffffffffffffaaaaaaebaaaeaaffaaaaaaabaaaebbffffffffffffffdfffbfffffffffff7fff
def chunk6_3 : List Nat := [anchor6_3, 0xaaaafbc8ffccff8cffcaffc0bf8cff0ceadcfed0ffccffdcebc0fff4ffccff5cfafbfbfbffe7fff7bbfbfffbefbfffffeafbf0ffeffffffffbfbf7fffffffffffacefaeeafccffccebaaffbeafaeff5efcecfcfcffccffdceeeefffcffceffdeaafbfafbafffffffaaafbfffaeff3fffe8fffdffffffffffebffffff3fff7fff, 0x8100c000cc00c000af02bb028f00ff00c000d050c44450500303230251015501800080008000c000aa022b02a00033009000d050d01050502002211150017111888c8888888c8c048a0200000b0c2f0188cc0089cccc444400810021440d550588888080888c80802a2a22220a0e2b0b089800d008dc40d400ab00a3008f00ff, 0xe888a800a8008000aa00a800a200a00088c0c040c40044408000000040005501a8a2a82080008000aa22aa20a000a0008880507100005451a002201111815551a8880008a8880000a808a802aa082b0008ac0081048d544508ae00a15ddf5555888a008200800200aa2a22220a0a2a0208ab00eb008d44d500ab20ab19df1557, 0xe0a0f010cc04dd00ae02b300cc00ff00c0c4c050c844dc544040405041005500a0a0a0908400e000a202a320ad00b901a0f0f0d0d0c0d45080b030b150405551880888808c00cf08aaa3aa09cf09ff0b80cc088944cc444500c8288b4c455455a2a0a2a08a08aa8a82abaaabae0bab2b00e420f144cc55d722ab22bb597f1737, (common6 ||| (sparsePacked 67 4874925565345068929217987221733417664331781916519770561871712839240183426545354571052518426251185339855887293326247912526056272034547568778627877722883396743006416066236753912268084984427940282833569793)), 0xcc00310180004100800021008000010180000001c000400080000000800040018000000100000000800020008000200180000001000040008000200080007001888800018800000080000000880800018080000080044044800000008884040180000000000000008000200088000201808800008084404180802000888c3333, 0xe8e8fffefffefffefffffffffffffffffffefffcfffefffefffffffffffffffffefefffefffefffefffffffffffffffffefefefefffefffefffffffffffffffffefefffefffefffefffffffffffffffffffefffefffefffefffffffffffffffffffefffefffefffefffffffffffffffffffefffefffefffeffffffffffff7fff]
def anchor6_4 : Nat := 0xa0a0e0e0a8a071d0a8a0a0a08a807f10a0a0f0f080805050a080703080007550a0a270b380a07010a0a230a228007330a0a270f280805050a0a2303220807170a8a8f888888840548a8a3eab8a8a5f5fa8a8a01080885454880a25238888475d88aa2000888840548aaa23a30a8a3f57a8aa20f804ed505588a225bf088f1717
def chunk6_4 : List Nat := [anchor6_4, 0xfc40cc00cc00d0008000b1008c009f00c0c0c0c0cc00cc4080008000cc0cd704e0b3b0b100234001a02322300809330f809100f040114051802030304008331f888c80008c0c8844880888008c0caf0080c4c080cc8cc44488048000cc0cdd048082208008010001a2aa22a20a0b2f0b00e800f108cf40df00ab20bb081f373f, 0xf0b0f010e400f100fa02f1008b000f00f0c0f010e040f4508000200000005101d020b01080008000f00272208000330180d080708000d050a000301100007011f800b0008a000a010a0320010e090f01808000a00800580f000000210a0f0c0bf080b08008000281020b32030f0b2b0f80f000f0008e50df00ab0033080f171f, 0xef00e800ec00dc00ee00a2008d00bf00ccc5cc44cc45dd450047000551055505a800a2008000e000a200b3002a00bb0010dc50f540c550d51099307770837157cc008000ec008800ce00a800ce008f00c0cd408444cc44cc00cd00054ccd4d4d8880a2808800aa00a200a002ac02ab0000dc00f700cd44ff008b20b7009d137f, 0x8004c000cc00c000af02bb028f00ff00c000d050c44450500303230251015501800080008000c000aa022b02a00033009000d050d01050502002211150017111888c8888888c8c048a0200000b0c2f0188cc0088cccc444400810021440d550588888080888c80802a2a22220a0e2b0b089800d008dc40d400ab00a3008f00ff, 0xa888a800a8008000aa00a800a200a00088c1c040c40144408001000040015501a8a2a82080008000aa22aa20a000a0008880507100005451a002201111815551a8880008a8880000a808a802aa082b0008ad0081048d544508af00a15ddf5555888a008200800200aa2a22220a0a2a0208ab00eb008d44d500ab20ab19df1557, 0xf8e0f090ff4fff55fa80f280ff0fff1ff0f4f0f0ff5fff5ff0f0f0f0df0ddf47f0f2f0b0ff4ff75ffaa2f2b0ff0f7f1ff0f0b0f0df5fd75ff0f0f0f0ff1fff5ff888f080ff5fff5ffa82f880ff0fff1ff0fcf0f0cffffffff0e0f0e0cf5f5f5ff0fab0b2ef5fff5ff2aaf2b2ef1fff3ff0f8b0f0cfffffffa0faf0facfff7fff, 0xccc0e800ec00dc00ef02bb028f00ff00ccc4dc54cc44dc540347230751055505a800a2008000e000aa02bb02aa003b0090dcd0f5d0d550d5309b317770837157cc8c8888ec8c8c04ce02a800cf0caf01c8cc408ccccc44cc00cd00254ccd5d4d8888a280888caa802a2b22232e0f2b0b08dd00f708dd44ff00ab20b7009f23ff]
def layer6 : List Nat := chunk6_0 ++ chunk6_1 ++ chunk6_2 ++ chunk6_3 ++ chunk6_4

def common7 : Nat := 0xfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def anchor7_0 : Nat := 0xfffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def chunk7_0 : List Nat := [anchor7_0]
def layer7 : List Nat := chunk7_0

def layers (k : Nat) : List Nat := [layer0,layer1,layer2,layer3,layer4,layer5,layer6,layer7].getD k []

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check0_0 : (chunk0_0.all fun a => covered a layer1) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cover0 : (layers 0).all (fun a => covered a (layers 1)) = true := by
  change (layer0.all (fun a => covered a layer1)) = true
  simp only [layer0, List.all_append, check0_0, Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check1_0 : (chunk1_0.all fun a => covered a layer2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check1_1 : (chunk1_1.all fun a => covered a layer2) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cover1 : (layers 1).all (fun a => covered a (layers 2)) = true := by
  change (layer1.all (fun a => covered a layer2)) = true
  simp only [layer1, List.all_append, check1_0, check1_1, Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_0 : (chunk2_0.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_1 : (chunk2_1.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_2 : (chunk2_2.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_3 : (chunk2_3.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_4 : (chunk2_4.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_5 : (chunk2_5.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_6 : (chunk2_6.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_7 : (chunk2_7.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_8 : (chunk2_8.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_9 : (chunk2_9.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_10 : (chunk2_10.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_11 : (chunk2_11.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_12 : (chunk2_12.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_13 : (chunk2_13.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_14 : (chunk2_14.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_15 : (chunk2_15.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_16 : (chunk2_16.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_17 : (chunk2_17.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check2_18 : (chunk2_18.all fun a => covered a layer3) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cover2 : (layers 2).all (fun a => covered a (layers 3)) = true := by
  change (layer2.all (fun a => covered a layer3)) = true
  simp only [layer2, List.all_append, check2_0, check2_1, check2_2, check2_3, check2_4, check2_5, check2_6, check2_7, check2_8, check2_9, check2_10, check2_11, check2_12, check2_13, check2_14, check2_15, check2_16, check2_17, check2_18, Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_0 : (chunk3_0.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_1 : (chunk3_1.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_2 : (chunk3_2.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_3 : (chunk3_3.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_4 : (chunk3_4.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_5 : (chunk3_5.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_6 : (chunk3_6.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_7 : (chunk3_7.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_8 : (chunk3_8.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_9 : (chunk3_9.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_10 : (chunk3_10.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_11 : (chunk3_11.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_12 : (chunk3_12.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_13 : (chunk3_13.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_14 : (chunk3_14.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_15 : (chunk3_15.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_16 : (chunk3_16.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_17 : (chunk3_17.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_18 : (chunk3_18.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_19 : (chunk3_19.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_20 : (chunk3_20.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_21 : (chunk3_21.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_22 : (chunk3_22.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_23 : (chunk3_23.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_24 : (chunk3_24.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_25 : (chunk3_25.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_26 : (chunk3_26.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_27 : (chunk3_27.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_28 : (chunk3_28.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_29 : (chunk3_29.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_30 : (chunk3_30.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_31 : (chunk3_31.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_32 : (chunk3_32.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_33 : (chunk3_33.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_34 : (chunk3_34.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_35 : (chunk3_35.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_36 : (chunk3_36.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_37 : (chunk3_37.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_38 : (chunk3_38.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_39 : (chunk3_39.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_40 : (chunk3_40.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_41 : (chunk3_41.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_42 : (chunk3_42.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_43 : (chunk3_43.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_44 : (chunk3_44.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_45 : (chunk3_45.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_46 : (chunk3_46.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_47 : (chunk3_47.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_48 : (chunk3_48.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_49 : (chunk3_49.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_50 : (chunk3_50.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_51 : (chunk3_51.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_52 : (chunk3_52.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_53 : (chunk3_53.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_54 : (chunk3_54.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_55 : (chunk3_55.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_56 : (chunk3_56.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_57 : (chunk3_57.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_58 : (chunk3_58.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_59 : (chunk3_59.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_60 : (chunk3_60.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_61 : (chunk3_61.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_62 : (chunk3_62.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_63 : (chunk3_63.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_64 : (chunk3_64.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_65 : (chunk3_65.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_66 : (chunk3_66.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_67 : (chunk3_67.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_68 : (chunk3_68.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_69 : (chunk3_69.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_70 : (chunk3_70.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_71 : (chunk3_71.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_72 : (chunk3_72.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_73 : (chunk3_73.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_74 : (chunk3_74.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_75 : (chunk3_75.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_76 : (chunk3_76.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_77 : (chunk3_77.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_78 : (chunk3_78.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_79 : (chunk3_79.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_80 : (chunk3_80.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_81 : (chunk3_81.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_82 : (chunk3_82.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_83 : (chunk3_83.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_84 : (chunk3_84.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_85 : (chunk3_85.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_86 : (chunk3_86.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_87 : (chunk3_87.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_88 : (chunk3_88.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_89 : (chunk3_89.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_90 : (chunk3_90.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_91 : (chunk3_91.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_92 : (chunk3_92.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check3_93 : (chunk3_93.all fun a => covered a layer4) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cover3 : (layers 3).all (fun a => covered a (layers 4)) = true := by
  change (layer3.all (fun a => covered a layer4)) = true
  simp only [layer3, List.all_append, check3_0, check3_1, check3_2, check3_3, check3_4, check3_5, check3_6, check3_7, check3_8, check3_9, check3_10, check3_11, check3_12, check3_13, check3_14, check3_15, check3_16, check3_17, check3_18, check3_19, check3_20, check3_21, check3_22, check3_23, check3_24, check3_25, check3_26, check3_27, check3_28, check3_29, check3_30, check3_31, check3_32, check3_33, check3_34, check3_35, check3_36, check3_37, check3_38, check3_39, check3_40, check3_41, check3_42, check3_43, check3_44, check3_45, check3_46, check3_47, check3_48, check3_49, check3_50, check3_51, check3_52, check3_53, check3_54, check3_55, check3_56, check3_57, check3_58, check3_59, check3_60, check3_61, check3_62, check3_63, check3_64, check3_65, check3_66, check3_67, check3_68, check3_69, check3_70, check3_71, check3_72, check3_73, check3_74, check3_75, check3_76, check3_77, check3_78, check3_79, check3_80, check3_81, check3_82, check3_83, check3_84, check3_85, check3_86, check3_87, check3_88, check3_89, check3_90, check3_91, check3_92, check3_93, Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_0 : (chunk4_0.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_1 : (chunk4_1.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_2 : (chunk4_2.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_3 : (chunk4_3.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_4 : (chunk4_4.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_5 : (chunk4_5.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_6 : (chunk4_6.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_7 : (chunk4_7.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_8 : (chunk4_8.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_9 : (chunk4_9.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_10 : (chunk4_10.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_11 : (chunk4_11.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_12 : (chunk4_12.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_13 : (chunk4_13.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_14 : (chunk4_14.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_15 : (chunk4_15.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_16 : (chunk4_16.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_17 : (chunk4_17.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_18 : (chunk4_18.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_19 : (chunk4_19.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_20 : (chunk4_20.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_21 : (chunk4_21.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_22 : (chunk4_22.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_23 : (chunk4_23.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_24 : (chunk4_24.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_25 : (chunk4_25.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_26 : (chunk4_26.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_27 : (chunk4_27.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_28 : (chunk4_28.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_29 : (chunk4_29.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_30 : (chunk4_30.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_31 : (chunk4_31.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_32 : (chunk4_32.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_33 : (chunk4_33.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_34 : (chunk4_34.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_35 : (chunk4_35.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_36 : (chunk4_36.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_37 : (chunk4_37.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_38 : (chunk4_38.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_39 : (chunk4_39.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_40 : (chunk4_40.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_41 : (chunk4_41.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check4_42 : (chunk4_42.all fun a => covered a layer5) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cover4 : (layers 4).all (fun a => covered a (layers 5)) = true := by
  change (layer4.all (fun a => covered a layer5)) = true
  simp only [layer4, List.all_append, check4_0, check4_1, check4_2, check4_3, check4_4, check4_5, check4_6, check4_7, check4_8, check4_9, check4_10, check4_11, check4_12, check4_13, check4_14, check4_15, check4_16, check4_17, check4_18, check4_19, check4_20, check4_21, check4_22, check4_23, check4_24, check4_25, check4_26, check4_27, check4_28, check4_29, check4_30, check4_31, check4_32, check4_33, check4_34, check4_35, check4_36, check4_37, check4_38, check4_39, check4_40, check4_41, check4_42, Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check5_0 : (chunk5_0.all fun a => covered a layer6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check5_1 : (chunk5_1.all fun a => covered a layer6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check5_2 : (chunk5_2.all fun a => covered a layer6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check5_3 : (chunk5_3.all fun a => covered a layer6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check5_4 : (chunk5_4.all fun a => covered a layer6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check5_5 : (chunk5_5.all fun a => covered a layer6) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cover5 : (layers 5).all (fun a => covered a (layers 6)) = true := by
  change (layer5.all (fun a => covered a layer6)) = true
  simp only [layer5, List.all_append, check5_0, check5_1, check5_2, check5_3, check5_4, check5_5, Bool.true_and]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check6_0 : (chunk6_0.all fun a => covered a layer7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check6_1 : (chunk6_1.all fun a => covered a layer7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check6_2 : (chunk6_2.all fun a => covered a layer7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check6_3 : (chunk6_3.all fun a => covered a layer7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem check6_4 : (chunk6_4.all fun a => covered a layer7) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem cover6 : (layers 6).all (fun a => covered a (layers 7)) = true := by
  change (layer6.all (fun a => covered a layer7)) = true
  simp only [layer6, List.all_append, check6_0, check6_1, check6_2, check6_3, check6_4, Bool.true_and]

theorem coverAll (k : Fin 7) :
    (layers k.val).all (fun a => covered a (layers (k.val+1))) = true := by
  fin_cases k
  · exact cover0
  · exact cover1
  · exact cover2
  · exact cover3
  · exact cover4
  · exact cover5
  · exact cover6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem lastLayer : (layers 7).all (fun a => !a.testBit goal) = true := by decide +kernel

def initial : List Nat := 0::1023::sampleBase

theorem initial_bound : ∀ u ∈ initial, u < 1024 := by
  intro u hu
  simp [initial,sampleBase] at hu
  rcases hu with h|h|h|h|h|h <;> subst u <;> decide

theorem startLayer : ∃ a ∈ layers 0, ∀ u ∈ initial, u ∈ keys a := by
  refine ⟨_, List.mem_cons_self, ?_⟩
  intro u hu
  simp [initial,sampleBase] at hu
  rcases hu with h|h|h|h|h|h <;> subst u <;> decide +kernel

theorem no_route (n k a : Nat) (hk : k+n = 7) (ha : a ∈ layers k)
    (h : Route (keys a) n) : False := by
  induction n generalizing k a with
  | zero =>
    have he : k = 7 := by omega
    subst k
    have hn := List.all_eq_true.mp lastLayer a ha
    cases h with
    | done hf => simp [(keys_spec.mp hf).2] at hn
  | succ n ih =>
    have hlen : k < 7 := by omega
    cases h with
    | go hz hroute =>
      have hcover := List.all_eq_true.mp (coverAll ⟨k,hlen⟩) a ha
      obtain ⟨b,hb,hab⟩ := cover_step hcover hz
      exact ih (k+1) b (by omega) hb (hroute.liftAll _ hab)

theorem lower : ∀ s, HasCircuitSize 4 antitone4 s → 8 ≤ s := by
  rintro s ⟨c,hf,hsize,he⟩
  by_contra! hs
  have hg : ∀ g ∈ c.gates, goodGate g := fun g h =>
    by simpa [goodGate,allowedOp] using hf g h
  have route := bwRun_route sampleBase initial c.gates c.output
    (by simp [initial]) (by simp [initial]) initial_bound
    (fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)) hg (bw_output_goal c hf he)
  have rt := route.pad (by simp [initial]) (7-c.gates.length)
  change c.gates.length ≤ s at hsize
  have hsz : c.gates.length + (7-c.gates.length) = 7 := by omega
  rw [hsz] at rt
  obtain ⟨a,ha,hA⟩ := startLayer
  exact no_route 7 0 a (by decide) ha (rt.liftAll _ hA)

end PrivateBase4.B6015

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

def tab0 (x : Fin 7 → Bool) : Bool := (1188731922705411722488454316031 : ℕ).testBit (tableIndex x)
def tab1 (x : Fin 6 → Bool) : Bool := (862013089611775 : ℕ).testBit (tableIndex x)
def tab2 (x : Fin 5 → Bool) : Bool := (20922367 : ℕ).testBit (tableIndex x)
def tab3 (x : Fin 4 → Bool) : Bool := (6015 : ℕ).testBit (tableIndex x)
theorem lb3 : ∀ s, HasCircuitSize 4 tab3 s → 8 ≤ s := PrivateBase4.B6015.lower

theorem eq2_0 : (fun x : Fin 4 → Bool => tab2 (insertBit ⟨0, by decide⟩ false x)) = tab3 := by
  have h : ∀ x : Fin 4 → Bool, tab2 (insertBit ⟨0, by decide⟩ false x) = tab3 x := by
    decide +kernel
  exact funext h
theorem lb2 : ∀ s, HasCircuitSize 5 tab2 s → 9 ≤ s := by
  refine size_ge_add_one_of_restrict tab2 ⟨0, by decide⟩ false
    ⟨bitsAt 12, by decide +kernel⟩
    ⟨bitsAt 7, bitsAt 0, by decide +kernel⟩
    8 ?_
  · rw [eq2_0]; intro s hs; have h := lb3 s hs; omega

theorem eq1_0 : (fun x : Fin 5 → Bool => tab1 (insertBit ⟨0, by decide⟩ false x)) = tab2 := by
  have h : ∀ x : Fin 5 → Bool, tab1 (insertBit ⟨0, by decide⟩ false x) = tab2 x := by
    decide +kernel
  exact funext h
def tab4 (x : Fin 5 → Bool) : Bool := (20922239 : ℕ).testBit (tableIndex x)
theorem eq4_0 : (fun x : Fin 4 → Bool => tab4 (insertBit ⟨0, by decide⟩ false x)) = tab3 := by
  have h : ∀ x : Fin 4 → Bool, tab4 (insertBit ⟨0, by decide⟩ false x) = tab3 x := by
    decide +kernel
  exact funext h
theorem lb4 : ∀ s, HasCircuitSize 5 tab4 s → 9 ≤ s := by
  refine size_ge_add_one_of_restrict tab4 ⟨0, by decide⟩ false
    ⟨bitsAt 3, by decide +kernel⟩
    ⟨bitsAt 7, bitsAt 0, by decide +kernel⟩
    8 ?_
  · rw [eq4_0]; intro s hs; have h := lb3 s hs; omega

theorem eq1_1 : (fun x : Fin 5 → Bool => tab1 (insertBit ⟨0, by decide⟩ true x)) = tab4 := by
  have h : ∀ x : Fin 5 → Bool, tab1 (insertBit ⟨0, by decide⟩ true x) = tab4 x := by
    decide +kernel
  exact funext h
theorem lb1 : ∀ s, HasCircuitSize 6 tab1 s → 11 ≤ s := by
  refine size_ge_add_two_of_restrict tab1 ⟨0, by decide⟩
    ⟨bitsAt 7, by decide +kernel⟩
    ⟨bitsAt 14, bitsAt 0, by decide +kernel⟩
    ⟨bitsAt 7, bitsAt 0, by decide +kernel⟩
    9 ?_ ?_
  · rw [eq1_0]; intro s hs; have h := lb2 s hs; omega
  · rw [eq1_1]; intro s hs; have h := lb4 s hs; omega

theorem eq0_0 : (fun x : Fin 6 → Bool => tab0 (insertBit ⟨0, by decide⟩ false x)) = tab1 := by
  have h : ∀ x : Fin 6 → Bool, tab0 (insertBit ⟨0, by decide⟩ false x) = tab1 x := by
    decide +kernel
  exact funext h
theorem lb0 : ∀ s, HasCircuitSize 7 tab0 s → 12 ≤ s := by
  refine size_ge_add_one_of_restrict tab0 ⟨0, by decide⟩ false
    ⟨bitsAt 14, by decide +kernel⟩
    ⟨bitsAt 15, bitsAt 0, by decide +kernel⟩
    11 ?_
  · rw [eq0_0]; intro s hs; have h := lb1 s hs; omega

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

def actual (x : Fin 7 → Bool) : Bool := (340282365732206540757962884943313895424 : ℕ).testBit (tableIndex x)

theorem actual_lower (s : ℕ) (h : HasCircuitSize 7 actual s) : 11 ≤ s := by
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

def witness : Circuit := ⟨[⟨.or, [0,1]⟩,
  ⟨.and, [2,7]⟩,
  ⟨.or, [5,6]⟩,
  ⟨.or, [8,9]⟩,
  ⟨.and, [5,6]⟩,
  ⟨.or, [3,11]⟩,
  ⟨.and, [10,12]⟩,
  ⟨.or, [2,3]⟩,
  ⟨.and, [11,14]⟩,
  ⟨.or, [4,15]⟩,
  ⟨.and, [13,16]⟩],17⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 actual 11 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo,witness]
  · decide +kernel

end PrivateRestrictionProof
end PEqualNP.Outside.V_meta_112934__k11

theorem PEqualNP.Outside.V_meta_112934__k11 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732206540757962884943313895424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732206540757962884943313895424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112934__k11.PrivateRestrictionProof.upper, PEqualNP.Outside.V_meta_112934__k11.PrivateRestrictionProof.actual_lower⟩

