import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
/- Helpers adapted from vipox233, L-lib-853 (PR #42978), Apache-2.0; reused from the checked no-base proof for L-meta-103496. -/

namespace PEqualNP.Outside.V_meta_108237__k10



namespace PrivateBase4.B383
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def goal : Nat := 105
def sampleRows : Fin 8 → Nat := ![8,9,10,3,12,5,6,7]
def sample (r : Fin 8) (i : Fin 4) : Bool := (sampleRows r).testBit i.val
def sampleBase : List Nat := [170,204,240,23]
def antitone4 (x : Fin 4 → Bool) : Bool := (383 : Nat).testBit (tableIndex x)

theorem base_on_rows : ∀ r : Fin 8,
    sampleBase.map (fun z => z.testBit r.val) = List.ofFn (sample r) := by decide +kernel
theorem goal_on_rows : ∀ r : Fin 8,
    goal.testBit r.val = antitone4 (sample r) := by decide +kernel

def bwOp : GateOp → List Nat → Nat
  | .and, xs => xs.foldr (· &&& ·) 255
  | .or, xs => xs.foldr (· ||| ·) 0
  | .not, xs => 255 ^^^ xs.headD 0
  | _, _ => 0

def bwGate (w : List Nat) (g : Gate) : Nat :=
    bwOp g.op (g.inputs.map fun k => w.getD k 0)

def bwRun (w : List Nat) (gs : List Gate) : List Nat :=
    gs.foldl (fun l g => l ++ [bwGate l g]) w

def allowedOp (op : GateOp) : Prop := op = .and ∨ op = .or ∨ op = .not
def goodGate (g : Gate) : Prop := allowedOp g.op ∧ g.inputs.length ≤ 2

theorem bw_not_on_row (r : Fin 8) (a : Nat) :
    (255 ^^^ a).testBit r.val = !(a.testBit r.val) := by
  rw [Nat.testBit_xor,show (255 : Nat) = 2^8-1 by decide, Nat.testBit_two_pow_sub_one]
  simp [r.isLt]

theorem bw_op_correct (r : Fin 8) (xs : List Nat) (o : GateOp) (ho : allowedOp o) :
    (bwOp o xs).testBit r.val = o.eval (xs.map fun v => v.testBit r.val) := by
  rcases ho with rfl|rfl|rfl
  · induction xs with
    | nil =>
      change (255 : Nat).testBit r.val = true
      rw [show (255 : Nat) = 2^8-1 by decide,Nat.testBit_two_pow_sub_one]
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

theorem bw_gate_correct (r : Fin 8) (w : List Nat) (g : Gate) (ho : allowedOp g.op) :
    (bwGate w g).testBit r.val =
    g.op.eval (g.inputs.map fun j => (w.map (fun n => n.testBit r.val)).getD j false) := by
  rw [bwGate,bw_op_correct r _ _ ho,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  symm
  simpa only [Nat.zero_testBit,Function.comp_apply] using List.getD_map w 0 (fun n : Nat => n.testBit r.val) (n := i)

theorem bw_run_correct (r : Fin 8) (w : List Nat) (gs : List Gate)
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
  have hi (r : Fin 8) :
      ((bwRun sampleBase c.gates).getD c.output 0).testBit r.val = goal.testBit r.val := by
    have hd : ((bwRun sampleBase c.gates).map (fun n => n.testBit r.val)).getD c.output false =
        ((bwRun sampleBase c.gates).getD c.output 0).testBit r.val :=
      by simpa only [Nat.zero_testBit] using List.getD_map (bwRun sampleBase c.gates) 0 (fun n : Nat => n.testBit r.val) (n := c.output)
    rw [← hd, bw_run_correct r sampleBase c.gates
      (fun g hg => by simpa [allowedOp] using (h g hg).1),base_on_rows,goal_on_rows]
    exact he (sample r)
  -- Since extended masks are eight bits, equality on the sampled positions suffices.
  have hb (w : List Nat) (gs : List Gate) (hw : ∀ v ∈ w, v < 256) :
      ∀ v ∈ bwRun w gs, v < 256 := by
    have ro (o : GateOp) (xs : List Nat) (hx : ∀ z ∈ xs, z < 256) : bwOp o xs < 256 := by
      cases o
      · induction xs with
        | nil => decide
        | cons z zs ih => exact Nat.and_lt_two_pow (n := 8) _ (ih (fun v hv => hx v (List.mem_cons_of_mem _ hv)))
      · induction xs with
        | nil => decide
        | cons z zs ih => exact Nat.or_lt_two_pow (n := 8) (hx z List.mem_cons_self) (ih (fun v hv => hx v (List.mem_cons_of_mem _ hv)))
      · cases xs with
        | nil => decide
        | cons z zs => exact Nat.xor_lt_two_pow (n := 8) (by decide) (hx z List.mem_cons_self)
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
  have hb' : (bwRun sampleBase c.gates).getD c.output 0 < 256 := by
    have hm := hb sampleBase c.gates (by intro v hv; simp [sampleBase] at hv; rcases hv with e|e|e|e <;> subst v <;> decide)
    by_cases ht : c.output < (bwRun sampleBase c.gates).length
    · rw [List.getD_eq_getElem _ _ ht]; exact hm _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; decide
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hx : i < 8
  · exact hi ⟨i,hx⟩
  · have hp : (2:Nat)^8 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb' hp),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show goal < 2^8 by decide) hp)]

inductive Made (s : List Nat) : Nat → Prop where
  | old {a} : a ∈ s → Made s a
  | invert {a} : a ∈ s → Made s (255 ^^^ a)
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
    (hs : ∀ s0 ∈ s, s0 < 256) : z < 256 := by
  cases h with
  | old hh => exact hs _ hh
  | invert hh => exact Nat.xor_lt_two_pow (n:=8) (by decide) (hs _ hh)
  | meet ha hb => exact Nat.and_lt_two_pow (n:=8) _ (hs _ hb)
  | join ha hb => exact Nat.or_lt_two_pow (n:=8) (hs _ ha) (hs _ hb)

theorem op_made (s : List Nat) (o : GateOp) (l : List Nat)
    (h0 : 0 ∈ s) (h255 : 255 ∈ s) (hs : ∀ v ∈ s, v < 256)
    (ha : ∀ v ∈ l, v ∈ s) (hl : l.length ≤ 2) (ho : allowedOp o) :
    Made s (bwOp o l) := by
  have bound (u : Nat) (h : u ∈ l) : u &&& 255 = u :=
    Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8) (hs _ (ha _ h))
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
      · change Made s (a &&& 255)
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
        · change Made s (a &&& (b &&& 255))
          rw [bound b hb]
          exact .meet as0 bs0
        · change Made s (a ||| (b ||| 0))
          rw [Nat.or_zero]
          exact .join as0 bs0
        · exact .invert as0
      | cons d ds => simp at hl <;> omega

theorem gate_made (s w : List Nat) (g : Gate) (h0 : 0 ∈ s) (h255 : 255 ∈ s)
    (hs : ∀ v ∈ s, v < 256) (hw : ∀ v ∈ w, v ∈ s) (hg : goodGate g) :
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
    (h0 : 0 ∈ s) (h1 : 255 ∈ s) (hb : ∀ v ∈ s, v < 256)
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
def keys (s : Nat) : List Nat := (List.range 256).filter (fun v => s.testBit v)

theorem keys_spec {s v : Nat} : v ∈ keys s ↔ v < 256 ∧ s.testBit v = true := by
  simp [keys]

def included (a b : Nat) : Bool := (a &&& b) == a

theorem included_bit {a b v : Nat} (h : included a b = true)
    (ha : a.testBit v = true) : b.testBit v = true := by
  have he : a &&& b = a := beq_iff_eq.mp h
  have hi := congrArg (fun n : Nat => n.testBit v) he
  simpa [Nat.testBit_and,ha] using hi

def gather (a : Nat) (s : List Nat) : Nat :=
  (s.filter (fun b => included a b)).foldl (· ||| ·) 0

namespace CoverImg

def wide : Nat := 2^256-1

def columns : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def col (i : Fin 8) := columns.getD i.val 0
def low (i : Fin 8) := wide ^^^ col i
def stride (i : Fin 8) := 2^i.val
def erase (i : Fin 8) := 255 ^^^ stride i
def down (s : Nat) (i : Fin 8) : Nat :=
  (s &&& low i) ||| ((s &&& col i) >>> stride i)
def up (s : Nat) (i : Fin 8) : Nat :=
  (s &&& col i) ||| ((s &&& low i) <<< stride i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem col_bit : ∀ (i : Fin 8) (y : Fin 256), (col i).testBit y.val = y.val.testBit i.val := by
  decide +kernel

theorem low_bit (i : Fin 8) (y : Fin 256) : (low i).testBit y.val = !y.val.testBit i.val := by
  rw [low,Nat.testBit_xor,col_bit]
  have h : wide.testBit y.val = true := (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true y.isLt)
  simp [h]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem erase_index : ∀ (i : Fin 8) (y : Fin 256),
    if y.val.testBit i.val then (y.val &&& erase i) + stride i = y.val
    else (y.val &&& erase i) = y.val := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem put_index : ∀ (i : Fin 8) (y : Fin 256),
    if y.val.testBit i.val then y.val ||| stride i = y.val
    else y.val ||| stride i = y.val + stride i := by
  decide +kernel

theorem down_hit (s y : Nat) (i : Fin 8) (hy : y < 256) (h : s.testBit y = true) :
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

theorem up_hit (s y : Nat) (i : Fin 8) (hy : y < 256) (h : s.testBit y = true) :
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

theorem erase_bound (i : Fin 8) : erase i < 2^8 := by
  fin_cases i <;> decide
theorem stride_bound (i : Fin 8) : stride i < 2^8 := by
  fin_cases i <;> decide

def andAt (x s : Nat) (i : Fin 8) := if x.testBit i.val then s else down s i
def orAt (x s : Nat) (i : Fin 8) := if x.testBit i.val then up s i else s

def maskAndAt (x s : Nat) (i : Fin 8) := if x.testBit i.val then s else s &&& erase i
def maskOrAt (x s : Nat) (i : Fin 8) := if x.testBit i.val then s ||| stride i else s

theorem and_fold (x y s : Nat) (l : List (Fin 8)) (hy : y < 256) (h : s.testBit y = true) :
    (l.foldl (andAt x) s).testBit (l.foldl (maskAndAt x) y) = true := by
  induction l generalizing s y with
  | nil => exact h
  | cons i l ih =>
    simp only [List.foldl_cons,andAt,maskAndAt]
    cases hi : x.testBit i.val
    · simp only [Bool.false_eq_true,ite_false]
      exact ih _ _ (Nat.and_lt_two_pow _ (erase_bound i)) (down_hit s y i hy h)
    · simpa [hi] using ih y s hy h

theorem or_fold (x y s : Nat) (l : List (Fin 8)) (hy : y < 256) (h : s.testBit y = true) :
    (l.foldl (orAt x) s).testBit (l.foldl (maskOrAt x) y) = true := by
  induction l generalizing s y with
  | nil => exact h
  | cons i l ih =>
    simp only [List.foldl_cons,orAt,maskOrAt]
    cases hi : x.testBit i.val
    · simpa [hi] using ih y s hy h
    · simp only [ite_true]
      exact ih _ _ (Nat.or_lt_two_pow hy (stride_bound i)) (up_hit s y i hy h)

theorem and_mask (x y m : Nat) (l : List (Fin 8)) :
    l.foldl (maskAndAt x) (y &&& m) = y &&& l.foldl (maskAndAt x) m := by
  induction l generalizing m with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons,maskAndAt]
    cases hi : x.testBit i.val
    · simp only [Bool.false_eq_true,ite_false,Nat.and_assoc]
      exact ih _
    · simpa [hi] using ih m

theorem or_mask (x y m : Nat) (l : List (Fin 8)) :
    l.foldl (maskOrAt x) (y ||| m) = y ||| l.foldl (maskOrAt x) m := by
  induction l generalizing m with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons,maskOrAt]
    cases hi : x.testBit i.val
    · simpa [hi] using ih m
    · simp only [ite_true,Nat.or_assoc]
      exact ih _

def idx := List.finRange 8

theorem and_id : ∀ x : Fin 256, idx.foldl (maskAndAt x.val) 255 = x.val := by decide +kernel
theorem or_id : ∀ x : Fin 256, idx.foldl (maskOrAt x.val) 0 = x.val := by decide +kernel

def meets (a x : Nat) := idx.foldl (andAt x) a
def joins (a x : Nat) := idx.foldl (orAt x) a

theorem meet_hit {a x y : Nat} (hx : x < 256) (hy : y < 256) (h : a.testBit y = true) :
    (meets a x).testBit (x &&& y) = true := by
  have hh := and_fold x y a idx hy h
  have e : y &&& 255 = y := by
    rw [show (255 : Nat) = 2^8-1 by decide,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hy]
  rw [← e, and_mask, and_id ⟨x,hx⟩] at hh
  simpa only [meets, joins, Nat.and_comm, Nat.or_comm] using hh

theorem join_hit {a x y : Nat} (hx : x < 256) (hy : y < 256) (h : a.testBit y = true) :
    (joins a x).testBit (x ||| y) = true := by
  have hh := or_fold x y a idx hy h
  have e : y ||| 0 = y := by simp
  rw [← e, or_mask, or_id ⟨x,hx⟩] at hh
  simpa only [meets, joins, Nat.and_comm, Nat.or_comm] using hh

end CoverImg

def covered (a : Nat) (s : List Nat) : Bool :=
  let b := gather a s
  included a b &&
    (keys a).all (fun x => b.testBit (255 ^^^ x) && included (CoverImg.meets a x ||| CoverImg.joins a x) b)

theorem made_in_gather {a z : Nat} {bs : List Nat} (h : covered a bs = true)
    (hz : Made (keys a) z) : (gather a bs).testBit z = true := by
  have hh : included a (gather a bs) = true ∧
      (keys a).all (fun x => (gather a bs).testBit (255 ^^^ x) && included (CoverImg.meets a x ||| CoverImg.joins a x) (gather a bs)) = true :=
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

def layer0 : List Nat := [
  0x8001000000001000000004000000000000000000000000000000000000800001
]

def layer1 : List Nat := [
  0x8001000000001000000004000000000000000000000000000000000080800005,
  0x8001000000001000000004000000000000000000000000000000000080800011,
  0x8001000000001000000004000000000000000000000000000000000080888081,
  0x8001000000001000000004000000000000000000000000000000000080810001,
  0x8001000000001000000004000000000000000000000000000088000080880001,
  0x800100000000100000000400000000000000000000a000000080000000a00001,
  0x8001000000001000000004000000010000000000000000000080000000800001,
  0x8001000000001000000004010000000000000000000000000000000000800001,
  0x8001000000001000800004000000000000000000000000000000000000800001,
  0x8001000080001001000004000000000000000000000000000080000000800001,
  0x8101150100001100000005000000000000000000000000000000000000800001,
  0x8001400000001000000004000000000000000000000000000080000000880001,
  0x8081000000001000000004000000000000000000000000000080000080800001,
  0x8401000000001000000004000000000000000000000000000000000000800001,
  0x9001000000001000000004000000000000000000000000000000000000800001
]

def layer2 : List Nat := [
  0x9409400400001001080004050000000000000000000000040085001481801415,
  0x940940001900900009008400000000000000000000000000048c00008d89908d,
  0x8001000000001411000004000000000000000000000000000088000089a8d491,
  0x9409400019009400080084000000000000000000000000000485004485815415,
  0x9191551100001100000005000000000000000000000000000189445489881011,
  0x800900042008100089081501080011000000000000a100140081001481a01405,
  0x800904040000101108080415000010000080000080a100100080001480a00011,
  0x800100000000100000080414000000000000000000a100000080000080a89081,
  0x800500800000900004000400000000000000000000a000000084000080a90081,
  0x800900000000100101000400000000000088000080a9100488880014a8a81005,
  0x8001000080001011880804010000110100800000808010108080041080a01411,
  0x80210000000010012000040000000500000000000000000000a0000080a88081,
  0x8401008424009400000015000000010000000000000000100000000081a10005,
  0x800940000000100000004400000011000080000080a000000088000488aa0001,
  0x80091404a800140588011404a802050000000004000000040081000400a00001,
  0x8081000000201011000004010000000000000000000000000088000080a89081,
  0x8001009400201021000004050000000000000000000000000081000480a10001,
  0x800940000000100008084400000000000088000080a914148888000088a81411,
  0x8081000000001011818804050000110000800000808000000080001480801001,
  0x8009000000001000880804000000100000000000008800040080000080888081,
  0x8001000000009400890004010000900000000000008000000081001480810001,
  0x8109040400001000890804040000000000000000008800040088000080880011,
  0x8001001500001000810815050000010000000000008000150081001480a01401,
  0x802940000800500020004400000000000080000080a8000400a0001480a84005,
  0xa0a91404a9aa15052800040400000500000000000000000000a00004a0a00005,
  0x900140009001940100000400000000000000000000000000008900048988c089,
  0x94091481bc009400000004000000000000000000000000000005001405a11405,
  0x84a15404800014010000050000000000000000000000000005a1040500a00405,
  0x80010000a000100188081505280815010081000080a110040080000480a01005,
  0x950955050d0055002800050000000000000000000055005400a5005400a00005,
  0x850155910100910000000500000000000000000000000000000000008589d481,
  0x8101150500001100a1001505000011000000000000a0000500a1000400a00005,
  0x8101151501001101010015050000000000000000000000000080000400800001,
  0x81211505a10015050000050000000000000000000000000000a11014a1a01405,
  0x91914444000011000000040000000000000000000000000000880044a9a85455,
  0x8009541400001000880954140000100000800000808940140080000080884001,
  0x940180843100b501000004000000000000000000000000000005000485a10005,
  0x940f40c420001000080084000000000000000000000000000000000080a10005,
  0x8081404400001011000005010000000000000000000000000088541480881101,
  0x8489008080029501080004000000000000000000000000000481001481811005,
  0x808100000000100000080400000000000080000080a150148080000081a00401,
  0x8405008405009000040004000000000000000000005000500085000000a000a1,
  0x942140053500f000080004000000000000000000000000000005005400a50005,
  0x840100840000100004000400000000000000000000a000100084000080a10001,
  0x8401001401001000810014040000000000000000000000100000000091800001,
  0x8809141108001000080015000000000000000000000000000000000089881411,
  0x94094488000010000800d40000000000000000000000000000c0000000990099,
  0x902140000000100000004400000000000000000000a100040080001480a84005,
  0x940914840c009401080084000000010000000000000000000080000081811001,
  0x9109040401001000990004140000000000000000008800040080000080880001,
  0xd00540d4110010000500040000000000000000000040000000c0000000890089,
  0xd40540c0110010001100840000000000000000000050000000c0000000810081
]

def layer3 : List Nat := [
  0x95bf50553f0050553f0055550000050000ff0054f0ff005400ff0054acaa5455,
  0xd4bd40c09903d5153d08c4000000000044fc0000ddfd5454ccfd0054fda9d49d,
  0x85a144c4a5a195952822959d2a223f2a000000000054005001ab54dcababf5bd,
  0xbdabf5a5bfaaf5a52a02a5052a02a500000000000055005405a55555a5a55515,
  0xd5ff55ff330333033f0fff0f00000000000000000055005400ff00fcffbffcbd,
  0x95bf54549d0f5405330355110202550100bf00549daf5404bfbb5415aaaa5405,
  0x949d40c43d0fd5d53c0dc4d4080a80aa44dd0000fdfd5054ccfd4054fdaad0ad,
  0x953f55550f0a5500bf3f55550f0a550000f50054f5ff545500f50054f5aa5405,
  0x94bd40800001d0153f3f440c0302bf2b008c000090bd40d48c9d0044ababbcbd,
  0x842d54548c285405ad2b54042d2a550584ad50548cad5054adaf5014adaa5005,
  0xa1ab1414abab1515abab1414abaa150581ab1014abab1014abab1014abaa1005,
  0x90294484b929d49db929c49db92ad5ab00880004808800848c890094bdaa54b9,
  0x942d5404bc2dd48dbc2f5404bd2ad589008c4004808cc08480af4004bdaad089,
  0x94891490a00ab5b19c891490a80ab5a114915014818150149491501481815005,
  0x84a95495ac2154b5ad2355b5a92205a0000100150001001505a1541505a01415,
  0x94091485bc0994859d099585bd0b95810085001494a514140085001495a11405,
  0x80a10000a0a11015a8285555282895910091000080a110148888445488a89595,
  0x88295415a8295415a92b5515a92a551588a95414a8a95414a9ab5414a9aa5415,
  0x81ab1515a1aa1515abab1515abaa150501a11414a1a11415a1a11415a1a01415,
  0x84a9000008281415a9a8c4d52822150984bd000089a954d48ca80054a9aad49d,
  0x80a114b4a0a094b5a9abb5b5282ab5a1048444448081545481811415a1a11415,
  0x94994055ab0b1111998955050b021101149d4054b9b915159d8d5414b9aa1515,
  0x919955d58109959d998855dd09089599008800448088008c008800dc89881499,
  0x850d55952528f5a0ad2d15352d28b5200000000000fd00f500f500d4f5a9d4a5,
  0x9d0d440c1909dc1d9909cc1d1100dc0044cc0000cc88448cccdd0054dd89dc9d,
  0x95bf10bfb500b0bf2f0005af0000afaa000000000050005004af04adacabacad,
  0x943d44ccbd3fdcdd3c2804083d2a1d2a40cc0000c0cc0000ccddc0d4dda9d0a9,
  0xdd9955993b03bb331d09dd990a00aa00000000000055005455dd44dcdd99dd9d,
  0xd5f555f5b5b5b5b50000afaf00000000000000000000000005af55fdafabfdfd,
  0x959d555500001111bdbf55550000110055dd4454b1bb5455ddff4454bbaa5455,
  0xd43dd0dcbc3dd0dd3d3b1c193d001d0040c00000c0cc00c440b10090d4a9d489,
  0xd5ffc4ccff00ff333f008c0000000000000000000000000055fd44ccfdb9fcfd,
  0x94a5c0c43121f5b52d0d84042102252104840000b4b5545485850404a5a10505,
  0x943dd0b43d2ff4a5bf3fb4353f2ab52040c00040c080000050f50054f5a10001,
  0xd53fd5ffff0fff0f3f00ff000f000f00000000000055005450f550f4f5adf4ad,
  0xffff44ccaa009d9d3b2a9d9d00000000000000000000000055ab0054ffab54fd,
  0xd435c0d53535f0f50d0d04050f00050000000000f0f000f040f500d4f4af00ad,
  0xb52ff0f53f0af501bf0ff5050f0a0500000000005010005050550054f5a50005,
  0x943f44cc303310110c0fd4dd0002302200cc0000c0ff40d400dd0054dcbbd4bd,
  0x959d54dc0d01dd111d11dc100100110040c00000ccccccccc0c0000099999c99,
  0xd50d54dc11001000dd0ddcdc1100100000c00000dddddcdc00c00000dd99dc99,
  0xdd3bdcbbff03fc333f00fc000b00b800000000000000000044dd44dcddbbdcbd,
  0xb5bf54fcbfafffaf2b0bac0c0b0a0f0a000000000000000005af10bcafafb0ad,
  0xa52f5505af2a5505af2f5505af2a550500a55004a5af540500a55004a5aa5405,
  0xb52b4404af0b5505bd2b5505af0a550110854004b5af501510a55014b5aa5405,
  0xd4bd40d53f3f50f5000055d50000550000f000d0f0f000f000fd00d4a8aa00ff,
  0xd5ff55ff3f00ff003f00ff0000000000000000000055005400ff00fc00ff00ff
]

def layer4 : List Nat := [
  0xf4fdc0d5bfbff5f5bdbdd5d53f2af5aff4fd40d4fdfdf5f5fdfdd4d4fdaff5ff,
  0xdddd55dd3f3ffffffdffddff3f2affaa55dd44dcffffdcfdddffc4dcffffddfd,
  0xd5bf54ffff3f55ffff3f55ffbf2a55ff40ff00fdffff54fdffff54fdffaa54ff,
  0xd5f555f5b5b5f5f5bfbfffff3f2affbf55f554f4f5f5f4f4fffffdfdffabfdfd,
  0xd5ff44cc3f3fffffffffffff3f2bffab44cc0000fffffcfcfffffcfcffbfffbf,
  0x95bf55ffb5bff5ffbfbf55ffbfaaffbf55ff54fcf5fff4fdffff54fdffabfcfd,
  0xbdbff5f5bfbff5f5bfbff5f5bfabf5a555f55555f5f55555f5f55555f5a55515,
  0xb5bf54fcbfbfffffbfbffcfcbfafffafd5ff50fcfffff0fcfffff0fcffaff0ad,
  0xddbf55d5bdbfd5ffbdbfd5ffbd2ad5ff55fd4455fdffd4ddfdffd4ddfdaad5fd,
  0xdc3dd4ddfc3ddcddfd3fddddfd2bdd9ddcfdd4dcfcfddcdcfdffdcdcfdabdc9d,
  0x95bf54fcbdbfdcfdbfbffdffbfaaffabd5ff54fcddffd4fcfffffcfdffbffcfd,
  0xdd9d55ddbf3fffffdd9dddddbf2bffbb55dd54dcffffdddddddddcdcffbbdd9d,
  0xbdbf44ccbfbfddddbdbfd5ddbfabffbbdddd4044ffffd0d5fdffd4dcffbbf5bd,
  0xd5ff55ffffffffff3f3fffff3f2bffab55ff54fcfffffcfcfffffcfcffbffcbd,
  0xddff55dd9d3fddddffbfdddd3f2bdd9dddff54dcddffdcdcffffdcddffabdc9d,
  0xdc3fdcfcff3ffcffff3ffcffff3bffbbc0cc40ccccccccccfffffcfcffbbfcbb,
  0xddffddddbfbfddddbfbfdddd3f2add99cccc4444ccccccccffffdcdcffbbdddd,
  0xf53ff5ffff3fffffff3fffffff2fffaf50f550f4f5fff4fd50f550f4f5aff4ad,
  0xddffc4ccffffffff3f3fcccc3f2affbbcccc0000fcfdfcfcfdffccccffbbffff,
  0xffff44ccbf3fddddffbfdddd3f2affbfddff0000ffff54dcffff0054ffabfcfd,
  0xfffff0ff3f3fffffffffffff3f2affaa50f000f0f0f000f0ffff00fcffff00ff,
  0xbfbf5555bfbf5555bfbf5555bfaa5555ffff5555ffff5555ffff5555ffaa5555,
  0xd5ffd5ffff3fffffff3fffff3f2affaa55fd54fcfdfdfcfcfdfdfcfcfdfdfcfd,
  0xd5ffd0fffffff0ff3f3fffff3f2affaf50ff00fcf0ff00fcfcfffcfffcaffcff,
  0xd5ff55ff3f3fffffffffffff3f2affaa00ff00fcfffffcff00ff00fcfffffcff,
  0xdd3fdcffff3ffcffff3ffcffff2bfcbbc4dd44dcddffdcfcccddccdcddbbdcbd,
  0xffffffffffffffff3f3fffff3f2affaa000000000055005455ff55ffffffffff
]

def layer5 : List Nat := [
  0xffffd5ffffffffffffffffffffbffffffdff54fffffffcfffffffcfffffffcff,
  0xf5fff5ffffffffffffffffffffbffffff5fff4fcfffffdfffffffcfdffffffff,
  0xfffff5ffffffffffffffffffffbffffff5ff54fcfffffcfdfffffdffffffffff,
  0xffffddffffffffffffffffffffbfffffddff54fcfffffcfcffffffffffffffff,
  0xfdfff5ffffffffffffffffffffbffffff5ffd5fdfffffdfdfffffdfdfffffdfd,
  0xddffddffffffffffffffffffffbfffffddffdcfdfffffdfffffffcfdfffffdff,
  0xffff55ffffffffffffffffffffbfffffffff54fcfffffcfcffffffffffffffff,
  0xffff55ffffffffffffffffffffbfffffffff54fdfffffcfffffffcfffffffdff,
  0xffffffffffffffffffffffffffbfffff55ff54fdfffffdfffffffcfdfffffdff,
  0xf5fff5ffffffffffffffffffffbffffff5fff4fcfffffffffffffcfcffffffff,
  0xffffddffffffffffffffffffffbfffffddff54fcfffffcfdfffffdffffffffff,
  0xffff55ffffffffffffffffffffbfffffffff55fdfffffdfdfffffdfdfffffdfd,
  0xffff55ffffffffffffffffffffbfffffffff54fcfffffffffffffcfcffffffff,
  0xfdffddffffffffffffffffffffbfffffddffd4fcfffffdfffffffcfdffffffff,
  0xffffffffffffffffffffffffffbfffff55ff55fdfffffdfdfffffdfdfffffdfd,
  0xfdfffdffffffffffffffffffffbfffffd5ffd4fdfffffdfdfffffdfdfffffdff,
  0xf5fff5ffffffffffffffffffffbffffff5fff4fdfffffcfdfffffdfffffffdff,
  0xddffddffffffffffffffffffffbfffffddffdcfcfffffdfdfffffdfdffffffff,
  0xffffffffffffffffffffffffffbfffff55ff54fcfffffcfcffffffffffffffff,
  0xddffddffffffffffffffffffffbfffffddffdcfffffffcfffffffcfffffffcff,
  0xfdffd5ffffffffffffffffffffbffffffdffd4fcfffffcfcffffffffffffffff,
  0xfdffddffffffffffffffffffffbfffffddffd4fcfffffffffffffcfcffffffff,
  0xfdffd5ffffffffffffffffffffbffffffdffd5fdfffffdfdfffffdfdfffffdfd,
  0xddffddffffffffffffffffffffbfffffddffddfdfffffdfdfffffdfdfffffdfd,
  0xf5fff5ffffffffffffffffffffbffffff5fff4fdfffffdfdfffffdfdfffffdff,
  0xfdffd5ffffffffffffffffffffbffffffdffd4fdfffffdfdfffffdfdfffffdff,
  0xf5fff5ffffffffffffffffffffbffffff5fff4fffffffcfffffffcfffffffcff,
  0xffffd5ffffffffffffffffffffbffffffdff54fcfffffdfffffffcfdffffffff,
  0xffffffffffffffffffffffffffbfffff55ff54fcfffffffffffffcfcffffffff,
  0xfffffdffffffffffffffffffffbfffffd5ff54fffffffcfffffffcfffffffcff,
  0xffffffffffffffffffffffffffbfffff55ff54fcfffffcfdfffffdffffffffff
]

def layer6 : List Nat := [
  0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff
]

def layers (k : Nat) : List Nat := [layer0,layer1,layer2,layer3,layer4,layer5,layer6].getD k []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check0_0 : covered 0x8001000000001000000004000000000000000000000000000000000000800001 layer1 = true := by
  unfold covered
  rw [show gather 0x8001000000001000000004000000000000000000000000000000000000800001 layer1 = 0x958155018000110180000501000001000000000000a000000088000080a98095 by decide +kernel]
  rw [show keys 0x8001000000001000000004000000000000000000000000000000000000800001 = [0, 23, 170, 204, 240, 255] by decide +kernel]
  decide +kernel

theorem cover0 : (layers 0).all (fun a => covered a (layers 1)) = true := by
  change (layer0.all (fun a => covered a layer1)) = true
  simp only [layer0, List.all_cons, List.all_nil, check0_0, Bool.true_and]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_0 : covered 0x8001000000001000000004000000000000000000000000000000000080800005 layer2 = true := by
  unfold covered
  rw [show gather 0x8001000000001000000004000000000000000000000000000000000080800005 layer2 = 0xb5bfd5c5bdaaf505a908d505280815010089000080a910148cad1054ada9d4dd by decide +kernel]
  rw [show keys 0x8001000000001000000004000000000000000000000000000000000080800005 = [0, 2, 23, 31, 170, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_1 : covered 0x8001000000001000000004000000000000000000000000000000000080800011 layer2 = true := by
  unfold covered
  rw [show gather 0x8001000000001000000004000000000000000000000000000000000080800011 layer2 = 0x9d995555990095118908d515000011010088000080a914148d8d4454ada9d4d5 by decide +kernel]
  rw [show keys 0x8001000000001000000004000000000000000000000000000000000080800011 = [0, 4, 23, 31, 170, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_2 : covered 0x8001000000001000000004000000000000000000000000000000000080888081 layer2 = true := by
  unfold covered
  rw [show gather 0x8001000000001000000004000000000000000000000000000000000080888081 layer2 = 0x95a9559199219511a9088515000015000000000000a9000404ad00048da9d49d by decide +kernel]
  rw [show keys 0x8001000000001000000004000000000000000000000000000000000080888081 = [0, 7, 15, 19, 23, 31, 170, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_3 : covered 0x8001000000001000000004000000000000000000000000000000000080810001 layer2 = true := by
  unfold covered
  rw [show gather 0x8001000000001000000004000000000000000000000000000000000080810001 layer2 = 0x958fd5d5bd22b5218d009505000091000000000000a00010048d00548da9d49d by decide +kernel]
  rw [show keys 0x8001000000001000000004000000000000000000000000000000000080810001 = [0, 16, 23, 31, 170, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_4 : covered 0x8001000000001000000004000000000000000000000000000088000080880001 layer2 = true := by
  unfold covered
  rw [show gather 0x8001000000001000000004000000000000000000000000000088000080880001 layer2 = 0x95995555992195118908c505000011000088000080a914148d8d5454adabd5dd by decide +kernel]
  rw [show keys 0x8001000000001000000004000000000000000000000000000088000080880001 = [0, 19, 23, 31, 51, 55, 170, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_5 : covered 0x800100000000100000000400000000000000000000a000000080000000a00001 layer2 = true := by
  unfold covered
  rw [show gather 0x800100000000100000000400000000000000000000a000000080000000a00001 layer2 = 0x95ad5585a808d111ad085515280815010089000080a9541588ad0014a9abd495 by decide +kernel]
  rw [show keys 0x800100000000100000000400000000000000000000a000000080000000a00001 = [0, 21, 23, 55, 85, 87, 170, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_6 : covered 0x8001000000001000000004000000010000000000000000000080000000800001 layer2 = true := by
  unfold covered
  rw [show gather 0x8001000000001000000004000000010000000000000000000080000000800001 layer2 = 0xb5a95595adaa9515a989d505a80a15010081000480a1101580a90414a9ab9495 by decide +kernel]
  rw [show keys 0x8001000000001000000004000000010000000000000000000080000000800001 = [0, 23, 55, 136, 170, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_7 : covered 0x8001000000001000000004010000000000000000000000000000000000800001 layer2 = true := by
  unfold covered
  rw [show gather 0x8001000000001000000004010000000000000000000000000000000000800001 layer2 = 0x958955d5a1289531a9881515280895010081000080a1101580ad541481a99595 by decide +kernel]
  rw [show keys 0x8001000000001000000004010000000000000000000000000000000000800001 = [0, 23, 160, 170, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_8 : covered 0x8001000000001000800004000000000000000000000000000000000000800001 layer2 = true := by
  unfold covered
  rw [show gather 0x8001000000001000800004000000000000000000000000000000000000800001 layer2 = 0x95895515a9089515b9895515a80a95010081000480a9501580a9041491a9d495 by decide +kernel]
  rw [show keys 0x8001000000001000800004000000000000000000000000000000000000800001 = [0, 23, 170, 191, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_9 : covered 0x8001000080001001000004000000000000000000000000000080000000800001 layer2 = true := by
  unfold covered
  rw [show gather 0x8001000080001001000004000000000000000000000000000080000000800001 layer2 = 0xb5a95585b9ab9515a8091505a80a15010081000480a1101485a91415a9a9d49d by decide +kernel]
  rw [show keys 0x8001000080001001000004000000000000000000000000000080000000800001 = [0, 23, 55, 170, 192, 204, 223, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_10 : covered 0x8101150100001100000005000000000000000000000000000000000000800001 layer2 = true := by
  unfold covered
  rw [show gather 0x8101150100001100000005000000000000000000000000000000000000800001 layer2 = 0x95b95595ad00d505a9001505000011000000000000f5005501ad5454ada9d495 by decide +kernel]
  rw [show keys 0x8101150100001100000005000000000000000000000000000000000000800001 = [0, 23, 168, 170, 200, 204, 224, 232, 234, 236, 240, 248, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_11 : covered 0x8001400000001000000004000000000000000000000000000080000000880001 layer2 = true := by
  unfold covered
  rw [show gather 0x8001400000001000000004000000000000000000000000000080000000880001 layer2 = 0xd5bd55dd9901d511ad09d515000011000088000080e954148ded5454adbbd5dd by decide +kernel]
  rw [show keys 0x8001400000001000000004000000000000000000000000000080000000880001 = [0, 19, 23, 55, 170, 204, 238, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_12 : covered 0x8081000000001000000004000000000000000000000000000080000080800001 layer2 = true := by
  unfold covered
  rw [show gather 0x8081000000001000000004000000000000000000000000000080000080800001 layer2 = 0xb5b955d5a9aa9515a9880505000015000080000080a1501485a95454a9a9d5d5 by decide +kernel]
  rw [show keys 0x8081000000001000000004000000000000000000000000000080000080800001 = [0, 23, 31, 55, 170, 204, 240, 247, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_13 : covered 0x8401000000001000000004000000000000000000000000000000000000800001 layer2 = true := by
  unfold covered
  rw [show gather 0x8401000000001000000004000000000000000000000000000000000000800001 layer2 = 0xd5afd5ddbd02f501bd00d505000001000000000000f5005405ed04559dbdd4bd by decide +kernel]
  rw [show keys 0x8401000000001000000004000000000000000000000000000000000000800001 = [0, 23, 170, 204, 240, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check1_14 : covered 0x9001000000001000000004000000000000000000000000000000000000800001 layer2 = true := by
  unfold covered
  rw [show gather 0x9001000000001000000004000000000000000000000000000000000000800001 layer2 = 0xd5bfd5ddbd01f501bd00d515000001000000000000fd005405ed4454adbdd4dd by decide +kernel]
  rw [show keys 0x9001000000001000000004000000000000000000000000000000000000800001 = [0, 23, 170, 204, 240, 252, 255] by decide +kernel]
  decide +kernel

theorem cover1 : (layers 1).all (fun a => covered a (layers 2)) = true := by
  change (layer1.all (fun a => covered a layer2)) = true
  simp only [layer1, List.all_cons, List.all_nil, check1_0, check1_1, check1_2, check1_3, check1_4, check1_5, check1_6, check1_7, check1_8, check1_9, check1_10, check1_11, check1_12, check1_13, check1_14, Bool.true_and]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_0 : covered 0x9409400400001001080004050000000000000000000000040085001481801415 layer3 = true := by
  unfold covered
  rw [show gather 0x9409400400001001080004050000000000000000000000040085001481801415 layer3 = 0xfdfff5ffbfabffbfbfbfff5f3b02fd0155dd4454fdff55ddddff55fdffbffdfd by decide +kernel]
  rw [show keys 0x9409400400001001080004050000000000000000000000040085001481801415 = [0, 2, 4, 10, 12, 23, 24, 31, 34, 36, 48, 50, 55, 66, 160, 162, 170, 187, 192, 204, 226, 238, 240, 243, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_1 : covered 0x940940001900900009008400000000000000000000000000048c00008d89908d layer3 = true := by
  unfold covered
  rw [show gather 0x940940001900900009008400000000000000000000000000048c00008d89908d layer3 = 0xfdffddffffafffbfbf0bfd9d1b0aff0a44fc0000ddfd54dcddff54fcffbffdfd by decide +kernel]
  rw [show keys 0x940940001900900009008400000000000000000000000000048c00008d89908d = [0, 2, 3, 7, 12, 15, 16, 19, 23, 24, 26, 27, 31, 50, 51, 55, 58, 170, 175, 184, 187, 204, 207, 216, 219, 220, 238, 240, 243, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_2 : covered 0x8001000000001411000004000000000000000000000000000088000089a8d491 layer3 = true := by
  unfold covered
  rw [show gather 0x8001000000001411000004000000000000000000000000000088000089a8d491 layer3 = 0xddffddffffbfffb7bfaaffff2b22bf2bc4fd0000ddfd54d4ddff55fdffbbfdfd by decide +kernel]
  rw [show keys 0x8001000000001411000004000000000000000000000000000088000089a8d491 = [0, 4, 7, 10, 12, 14, 15, 19, 21, 23, 24, 27, 31, 51, 55, 170, 192, 196, 202, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_3 : covered 0x9409400019009400080084000000000000000000000000000485004485815415 layer3 = true := by
  unfold covered
  rw [show gather 0x9409400019009400080084000000000000000000000000000485004485815415 layer3 = 0xfdfffdffffabffbfbf0bfd1d3b02fd0044fc0000ddfd54dcddfd55ddfdbffdfd by decide +kernel]
  rw [show keys 0x9409400019009400080084000000000000000000000000000485004485815415 = [0, 2, 4, 10, 12, 14, 16, 23, 24, 26, 31, 34, 38, 48, 50, 55, 58, 170, 175, 187, 202, 204, 207, 216, 219, 220, 238, 240, 243, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_4 : covered 0x9191551100001100000005000000000000000000000000000189445489881011 layer3 = true := by
  unfold covered
  rw [show gather 0x9191551100001100000005000000000000000000000000000189445489881011 layer3 = 0xddfd55fdbfb7bfb7bdbfffff0a00bb0055dd4454b1ff5455ddff55fdffbbfdfd by decide +kernel]
  rw [show keys 0x9191551100001100000005000000000000000000000000000189445489881011 = [0, 4, 12, 19, 23, 24, 27, 31, 34, 36, 38, 42, 46, 48, 51, 55, 56, 168, 170, 200, 204, 224, 228, 232, 234, 236, 238, 240, 244, 247, 248, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_5 : covered 0x800900042008100089081501080011000000000000a100140081001481a01405 layer3 = true := by
  unfold covered
  rw [show gather 0x800900042008100089081501080011000000000000a100140081001481a01405 layer3 = 0xbdbf55d5bfabf5b5bfafd5b5bfabf5b59dbd5454bdff55f5bdff54d5fdabd5b5 by decide +kernel]
  rw [show keys 0x800900042008100089081501080011000000000000a100140081001481a01405 = [0, 2, 10, 12, 21, 23, 24, 31, 34, 36, 48, 55, 66, 68, 80, 85, 87, 136, 140, 155, 160, 168, 170, 172, 179, 184, 187, 191, 204, 211, 221, 226, 240, 243, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_6 : covered 0x800904040000101108080415000010000080000080a100100080001480a00011 layer3 = true := by
  unfold covered
  rw [show gather 0x800904040000101108080415000010000080000080a100100080001480a00011 layer3 = 0x9dbf55ddb9bb5515bfbfd5ddabaa7537ddfd5454f9ff54d5fdff5455ffbbd4fd by decide +kernel]
  rw [show keys 0x800904040000101108080415000010000080000080a100100080001480a00011 = [0, 4, 21, 23, 31, 34, 36, 55, 68, 80, 85, 87, 95, 119, 140, 160, 162, 164, 170, 179, 187, 192, 196, 204, 226, 234, 240, 243, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_7 : covered 0x800100000000100000080414000000000000000000a100000080000080a89081 layer3 = true := by
  unfold covered
  rw [show gather 0x800100000000100000080414000000000000000000a100000080000080a89081 layer3 = 0x95bf55ddbdbff5f5bdafd5fd2d2ab5bbc4fd0000fdff54f5ccfd44d4fdbbd5bd by decide +kernel]
  rw [show keys 0x800100000000100000080414000000000000000000a100000080000080a89081 = [0, 7, 12, 15, 19, 21, 23, 31, 55, 80, 85, 87, 162, 164, 170, 179, 204, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_8 : covered 0x800500800000900004000400000000000000000000a000000084000080a90081 layer3 = true := by
  unfold covered
  rw [show gather 0x800500800000900004000400000000000000000000a000000084000080a90081 layer3 = 0xd5bdd5d5bd3ff5f5bf3fd53d2f2abf2b44fc0000fdfd54f5ccfd00d4ffaffcbd by decide +kernel]
  rw [show keys 0x800500800000900004000400000000000000000000a000000084000080a90081 = [0, 7, 16, 19, 21, 23, 31, 50, 55, 85, 87, 170, 186, 204, 207, 231, 240, 242, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_9 : covered 0x800900000000100101000400000000000088000080a9100488880014a8a81005 layer3 = true := by
  unfold covered
  rw [show gather 0x800900000000100101000400000000000088000080a9100488880014a8a81005 layer3 = 0xfdbf55d5bfafd515bfbfd5d5afaa551dddff5454ffff55d5ffff5455ffabd5dd by decide +kernel]
  rw [show keys 0x800900000000100101000400000000000088000080a9100488880014a8a81005 = [0, 2, 12, 19, 21, 23, 27, 29, 31, 34, 36, 51, 55, 59, 63, 66, 76, 80, 83, 85, 87, 95, 115, 119, 170, 184, 192, 204, 240, 243, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_10 : covered 0x8001000080001011880804010000110100800000808010108080041080a01411 layer3 = true := by
  unfold covered
  rw [show gather 0x8001000080001011880804010000110100800000808010108080041080a01411 layer3 = 0x9dbb55f5ababd5b5bbabf5f5abaaf5b59dbd5454b9b95555bdaf5455b9abd595 by decide +kernel]
  rw [show keys 0x8001000080001011880804010000110100800000808010108080041080a01411 = [0, 4, 10, 12, 21, 23, 31, 36, 42, 55, 63, 68, 76, 87, 95, 119, 128, 136, 140, 160, 170, 179, 187, 191, 192, 196, 204, 223, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_11 : covered 0x80210000000010012000040000000500000000000000000000a0000080a88081 layer3 = true := by
  unfold covered
  rw [show gather 0x80210000000010012000040000000500000000000000000000a0000080a88081 layer3 = 0xf5bfd5ffffbfffffbfbfffffbf2affabc4fd4004c9fdd4d4ddff54fdffaffdbd by decide +kernel]
  rw [show keys 0x80210000000010012000040000000500000000000000000000a0000080a88081 = [0, 7, 15, 19, 21, 23, 31, 53, 55, 136, 138, 170, 189, 192, 204, 240, 245, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_12 : covered 0x8401008424009400000015000000010000000000000000100000000081a10005 layer3 = true := by
  unfold covered
  rw [show gather 0x8401008424009400000015000000010000000000000000100000000081a10005 layer3 = 0xf5bff5ffffafffbfbf2fffbdbf2bbfab00850014d4fd14f551ff54fcffaff5bd by decide +kernel]
  rw [show keys 0x8401008424009400000015000000010000000000000000100000000081a10005 = [0, 2, 16, 21, 23, 24, 31, 68, 136, 168, 170, 172, 202, 204, 207, 218, 221, 226, 231, 240, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_13 : covered 0x800940000000100000004400000011000080000080a000000088000488aa0001 layer3 = true := by
  unfold covered
  rw [show gather 0x800940000000100000004400000011000080000080a000000088000488aa0001 layer3 = 0xddbf55d5bf3fd5f5bfbf55ddaf2aff3fddff54d4fdff55f5ffff54d5bfabfdff by decide +kernel]
  rw [show keys 0x800940000000100000004400000011000080000080a000000088000488aa0001 = [0, 17, 19, 21, 23, 27, 31, 34, 51, 55, 85, 87, 95, 119, 136, 140, 170, 174, 204, 238, 240, 243, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_14 : covered 0x80091404a800140588011404a802050000000004000000040081000400a00001 layer3 = true := by
  unfold covered
  rw [show gather 0x80091404a800140588011404a802050000000004000000040081000400a00001 layer3 = 0xbdaf5595bfafd5bdbfafd5b5bfabd5bd89af5415bfafd495afaf5415bfabd49d by decide +kernel]
  rw [show keys 0x80091404a800140588011404a802050000000004000000040081000400a00001 = [0, 21, 23, 34, 48, 55, 66, 98, 136, 138, 145, 155, 157, 159, 162, 170, 172, 176, 187, 191, 192, 194, 202, 204, 219, 221, 223, 226, 234, 236, 240, 243, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_15 : covered 0x8081000000201011000004010000000000000000000000000088000080a89081 layer3 = true := by
  unfold covered
  rw [show gather 0x8081000000201011000004010000000000000000000000000088000080a89081 layer3 = 0xd5fd55f5bdbdb5b5a9aaffff2a2abfbb84bd000089fd54d48daf55fdafabfdfd by decide +kernel]
  rw [show keys 0x8081000000201011000004010000000000000000000000000088000080a89081 = [0, 7, 12, 15, 19, 21, 23, 31, 51, 55, 160, 170, 192, 196, 204, 213, 240, 247, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_16 : covered 0x8001009400201021000004050000000000000000000000000081000480a10001 layer3 = true := by
  unfold covered
  rw [show gather 0x8001009400201021000004050000000000000000000000000081000480a10001 layer3 = 0xd5fdd5f5bdbff5f5bfbfbfbf3f2ab5a144c44444f0f154f4d5ff55fdffaffdfd by decide +kernel]
  rw [show keys 0x8001009400201021000004050000000000000000000000000081000480a10001 = [0, 16, 21, 23, 31, 34, 48, 55, 160, 162, 170, 192, 197, 204, 213, 226, 228, 231, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_17 : covered 0x800940000000100008084400000000000088000080a914148888000088a81411 layer3 = true := by
  unfold covered
  rw [show gather 0x800940000000100008084400000000000088000080a914148888000088a81411 layer3 = 0xddbd55d5bb2bd515bdbfd555ab2a5515ddfd5454fdff5555fdff5454ffabd5dd by decide +kernel]
  rw [show keys 0x800940000000100008084400000000000088000080a914148888000088a81411 = [0, 4, 10, 12, 19, 21, 23, 27, 31, 51, 55, 59, 63, 66, 68, 74, 76, 80, 83, 85, 87, 95, 115, 119, 170, 174, 179, 187, 204, 238, 240, 243, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_18 : covered 0x8081000000001011818804050000110000800000808000000080001480801001 layer3 = true := by
  unfold covered
  rw [show gather 0x8081000000001011818804050000110000800000808000000080001480801001 layer3 = 0x95bf55f5abab95bdbfbff5fdabaab5bdd5fd5454b9bb55ddfdff54ddbbabd5dd by decide +kernel]
  rw [show keys 0x8081000000001011818804050000110000800000808000000080001480801001 = [0, 12, 23, 31, 34, 36, 55, 87, 95, 119, 136, 140, 160, 162, 170, 179, 183, 184, 191, 192, 196, 204, 240, 247, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_19 : covered 0x8009000000001000880804000000100000000000008800040080000080888081 layer3 = true := by
  unfold covered
  rw [show gather 0x8009000000001000880804000000100000000000008800040080000080888081 layer3 = 0xddad55ddbd2dfdbdfdafddfdbd2afda9c4fd4004ddfddcfdccff40d4fdbbdcbd by decide +kernel]
  rw [show keys 0x8009000000001000880804000000100000000000008800040080000080888081 = [0, 7, 15, 19, 23, 31, 55, 66, 83, 87, 140, 170, 179, 187, 191, 204, 240, 243, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_20 : covered 0x8001000000009400890004010000900000000000008000000081001480810001 layer3 = true := by
  unfold covered
  rw [show gather 0x8001000000009400890004010000900000000000008000000081001480810001 layer3 = 0x9dbdd5bdbdaffdbdbfbffdbdbf2bfda144cd4454dcfd54fdddfd14d5fda9dcbd by decide +kernel]
  rw [show keys 0x8001000000009400890004010000900000000000008000000081001480810001 = [0, 16, 23, 31, 34, 36, 48, 55, 87, 140, 143, 160, 170, 184, 187, 191, 202, 204, 207, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_21 : covered 0x8109040400001000890804040000000000000000008800040088000080880011 layer3 = true := by
  unfold covered
  rw [show gather 0x8109040400001000890804040000000000000000008800040088000080880011 layer3 = 0x9d9d55dd9909dd9dbdbfdddd1908dd9955dd4454fdbb54ddddff44dcffabdcdd by decide +kernel]
  rw [show keys 0x8109040400001000890804040000000000000000008800040088000080880011 = [0, 4, 19, 23, 31, 51, 55, 66, 83, 87, 162, 170, 179, 184, 187, 191, 204, 226, 234, 240, 243, 248, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_22 : covered 0x8001001500001000810815050000010000000000008000150081001480a01401 layer3 = true := by
  unfold covered
  rw [show gather 0x8001001500001000810815050000010000000000008000150081001480a01401 layer3 = 0x95bf55d5afabf5b5bfbf5575afaaf52555fd5454fdff55f5fdff54d5ffabd5f5 by decide +kernel]
  rw [show keys 0x8001001500001000810815050000010000000000008000150081001480a01401 = [0, 10, 12, 21, 23, 31, 34, 36, 48, 55, 64, 66, 68, 87, 136, 160, 162, 168, 170, 172, 179, 184, 191, 204, 224, 226, 228, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_23 : covered 0x802940000800500020004400000000000080000080a8000400a0001480a84005 layer3 = true := by
  unfold covered
  rw [show gather 0x802940000800500020004400000000000080000080a8000400a0001480a84005 layer3 = 0xfdbf55d5bf2fd555bf3fd555af2a5515dcff5454fdff5455ffff5455ffabd4dd by decide +kernel]
  rw [show keys 0x802940000800500020004400000000000080000080a8000400a0001480a84005 = [0, 2, 14, 19, 21, 23, 31, 34, 36, 53, 55, 66, 83, 85, 87, 95, 119, 170, 174, 189, 204, 206, 219, 238, 240, 243, 245, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_24 : covered 0xa0a91404a9aa15052800040400000500000000000000000000a00004a0a00005 layer3 = true := by
  unfold covered
  rw [show gather 0xa0a91404a9aa15052800040400000500000000000000000000a00004a0a00005 layer3 = 0xbdbff5fdbfafffbfababbd1dabaabf0f81ab1014abff1054afaf55fdafaff5bd by decide +kernel]
  rw [show keys 0xa0a91404a9aa15052800040400000500000000000000000000a00004a0a00005 = [0, 2, 21, 23, 29, 31, 34, 53, 55, 136, 138, 162, 170, 187, 189, 192, 194, 200, 202, 204, 209, 211, 213, 215, 216, 219, 221, 223, 226, 234, 236, 240, 243, 245, 247, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_25 : covered 0x900140009001940100000400000000000000000000000000008900048988c089 layer3 = true := by
  unfold covered
  rw [show gather 0x900140009001940100000400000000000000000000000000008900048988c089 layer3 = 0xddffddffffbffdffbf2fffafbf2afdab44fc4004ddfdd4d4cdffd5fdffbbfdfd by decide +kernel]
  rw [show keys 0x900140009001940100000400000000000000000000000000008900048988c089 = [0, 3, 7, 14, 15, 19, 23, 24, 27, 31, 34, 48, 51, 55, 170, 192, 202, 204, 207, 208, 220, 223, 238, 240, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_26 : covered 0x94091481bc009400000004000000000000000000000000000005001405a11405 layer3 = true := by
  unfold covered
  rw [show gather 0x94091481bc009400000004000000000000000000000000000005001405a11405 layer3 = 0xfdbffdffffafffbfbf0bff85bf0bbf810085001494f5145455fd55fdfdbffdbd by decide +kernel]
  rw [show keys 0x94091481bc009400000004000000000000000000000000000005001405a11405 = [0, 2, 10, 12, 16, 21, 23, 24, 26, 34, 36, 48, 50, 170, 202, 204, 207, 218, 219, 220, 221, 223, 224, 231, 234, 236, 240, 243, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_27 : covered 0x84a15404800014010000050000000000000000000000000005a1040500a00405 layer3 = true := by
  unfold covered
  rw [show gather 0x84a15404800014010000050000000000000000000000000005a1040500a00405 layer3 = 0xfdfff5f5bfbff5b5bf23ffbfab22f5a100bf00559dff5455bfbf55fdafaffdfd by decide +kernel]
  rw [show keys 0x84a15404800014010000050000000000000000000000000005a1040500a00405 = [0, 2, 10, 21, 23, 32, 34, 42, 48, 53, 55, 56, 58, 168, 170, 192, 202, 204, 223, 226, 234, 236, 238, 240, 245, 247, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_28 : covered 0x80010000a000100188081505280815010081000080a110040080000480a01005 layer3 = true := by
  unfold covered
  rw [show gather 0x80010000a000100188081505280815010081000080a110040080000480a01005 layer3 = 0xbdaf5595bfabd595bfafd5d5bfabd59599bd5414bdaf5415b9af5455bdabd595 by decide +kernel]
  rw [show keys 0x80010000a000100188081505280815010081000080a110040080000480a01005 = [0, 2, 12, 21, 23, 31, 34, 55, 66, 76, 80, 85, 87, 95, 112, 119, 128, 136, 138, 140, 147, 155, 157, 160, 162, 168, 170, 172, 179, 187, 191, 192, 204, 221, 223, 240, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_29 : covered 0x950955050d0055002800050000000000000000000055005400a5005400a00005 layer3 = true := by
  unfold covered
  rw [show gather 0x950955050d0055002800050000000000000000000055005400a5005400a00005 layer3 = 0xfdfff5ffffafffafbf3fff552f0aff0000f50054f5ff545555ff55fdf5fff5ff by decide +kernel]
  rw [show keys 0x950955050d0055002800050000000000000000000055005400a5005400a00005 = [0, 2, 21, 23, 34, 36, 38, 48, 50, 53, 55, 66, 68, 70, 80, 82, 84, 86, 168, 170, 187, 189, 200, 202, 204, 206, 216, 218, 219, 224, 226, 232, 234, 236, 238, 240, 243, 248, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_30 : covered 0x850155910100910000000500000000000000000000000000000000008589d481 layer3 = true := by
  unfold covered
  rw [show gather 0x850155910100910000000500000000000000000000000000000000008589d481 layer3 = 0xddffd5ffffbfffbfbf2dffbf2f28bf200000000000fd00f555ff55fdffbffdfd by decide +kernel]
  rw [show keys 0x850155910100910000000500000000000000000000000000000000008589d481 = [0, 7, 10, 12, 14, 15, 16, 19, 23, 24, 26, 31, 168, 170, 200, 204, 207, 216, 224, 228, 231, 232, 234, 236, 238, 240, 248, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_31 : covered 0x8101150500001100a1001505000011000000000000a0000500a1000400a00005 layer3 = true := by
  unfold covered
  rw [show gather 0x8101150500001100a1001505000011000000000000a0000500a1000400a00005 layer3 = 0xb5bf55d5afaaf5b5bfbf5575afaaf52555fd5454f5ff54f5fdff54d5ffabd4f5 by decide +kernel]
  rw [show keys 0x8101150500001100a1001505000011000000000000a0000500a1000400a00005 = [0, 2, 21, 23, 34, 48, 53, 55, 64, 66, 85, 87, 136, 140, 160, 162, 168, 170, 172, 184, 189, 191, 200, 204, 224, 226, 232, 234, 236, 240, 248, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_32 : covered 0x8101151501001101010015050000000000000000000000000080000400800001 layer3 = true := by
  unfold covered
  rw [show gather 0x8101151501001101010015050000000000000000000000000080000400800001 layer3 = 0xd5ff55ffb3abb79fbfafffdfabaa959d01a91454a1fd14dda1ff14fdffbffcbd by decide +kernel]
  rw [show keys 0x8101151501001101010015050000000000000000000000000080000400800001 = [0, 23, 34, 55, 160, 162, 168, 170, 172, 184, 192, 200, 204, 216, 224, 226, 228, 232, 234, 236, 240, 248, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_33 : covered 0x81211505a10015050000050000000000000000000000000000a11014a1a01405 layer3 = true := by
  unfold covered
  rw [show gather 0x81211505a10015050000050000000000000000000000000000a11014a1a01405 layer3 = 0xfdfff5ffffbfffbfbfabffbfafaabf0501a11414a1f51455f5ff55fdffaffdfd by decide +kernel]
  rw [show keys 0x81211505a10015050000050000000000000000000000000000a11014a1a01405 = [0, 2, 10, 12, 21, 23, 24, 29, 31, 34, 36, 44, 48, 53, 55, 168, 170, 192, 194, 200, 202, 204, 216, 221, 223, 224, 226, 232, 234, 236, 240, 245, 248, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_34 : covered 0x91914444000011000000040000000000000000000000000000880044a9a85455 layer3 = true := by
  unfold covered
  rw [show gather 0x91914444000011000000040000000000000000000000000000880044a9a85455 layer3 = 0xffffd5fdffb5ffbfbfbfffff0000110055dd4454b1bb5455ddff55fdffbbfdfd by decide +kernel]
  rw [show keys 0x91914444000011000000040000000000000000000000000000880044a9a85455 = [0, 2, 4, 6, 10, 12, 14, 19, 21, 23, 24, 27, 29, 31, 34, 38, 51, 55, 170, 200, 204, 226, 230, 234, 238, 240, 244, 247, 248, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_35 : covered 0x8009541400001000880954140000100000800000808940140080000080884001 layer3 = true := by
  unfold covered
  rw [show gather 0x8009541400001000880954140000100000800000808940140080000080884001 layer3 = 0xddbf55ddbf2b5515ffbfddddbf2a5515ddfd5454fdffdcddfdff5454ffbbdcdd by decide +kernel]
  rw [show keys 0x8009541400001000880954140000100000800000808940140080000080884001 = [0, 14, 19, 23, 31, 55, 66, 68, 78, 80, 83, 87, 95, 119, 140, 162, 164, 170, 172, 174, 176, 179, 187, 191, 204, 226, 228, 234, 236, 238, 240, 243, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_36 : covered 0x940180843100b501000004000000000000000000000000000005000485a10005 layer3 = true := by
  unfold covered
  rw [show gather 0x940180843100b501000004000000000000000000000000000005000485a10005 layer3 = 0xfdfff5ffffafffbfbf0fff052f0aaf2104840000f4f55454d5fd55fdfdbdfdfd by decide +kernel]
  rw [show keys 0x940180843100b501000004000000000000000000000000000005000485a10005 = [0, 2, 16, 21, 23, 24, 26, 31, 34, 48, 50, 170, 192, 200, 202, 204, 205, 207, 216, 220, 221, 226, 231, 239, 240, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_37 : covered 0x940f40c420001000080084000000000000000000000000000000000080a10005 layer3 = true := by
  unfold covered
  rw [show gather 0x940f40c420001000080084000000000000000000000000000000000080a10005 layer3 = 0xfffff5ffffbfffbfbf2fffdf0f0a3f2a00cc0000d0ff40d455ff54fcffbffcfd by decide +kernel]
  rw [show keys 0x940f40c420001000080084000000000000000000000000000000000080a10005 = [0, 2, 16, 21, 23, 31, 170, 175, 187, 204, 221, 226, 230, 231, 238, 240, 241, 242, 243, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_38 : covered 0x8081404400001011000005010000000000000000000000000088541480881101 layer3 = true := by
  unfold covered
  rw [show gather 0x8081404400001011000005010000000000000000000000000088541480881101 layer3 = 0xd5fd55f5bfbfb5b5b9abffbf2b223f2b149d4054b9fd15559daf55fdbfabfdfd by decide +kernel]
  rw [show keys 0x8081404400001011000005010000000000000000000000000088541480881101 = [0, 8, 12, 19, 23, 31, 34, 36, 42, 44, 46, 51, 55, 160, 168, 170, 192, 196, 204, 226, 230, 238, 240, 247, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_39 : covered 0x8489008080029501080004000000000000000000000000000481001481811005 layer3 = true := by
  unfold covered
  rw [show gather 0x8489008080029501080004000000000000000000000000000481001481811005 layer3 = 0xfdbff5fdbfafffbfbf8bfd9dab0abfab54fd5014ddfd5454ddff55fdffaff5bd by decide +kernel]
  rw [show keys 0x8489008080029501080004000000000000000000000000000481001481811005 = [0, 2, 12, 16, 23, 24, 31, 34, 36, 48, 55, 58, 170, 187, 192, 200, 202, 204, 207, 209, 223, 231, 240, 243, 247, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_40 : covered 0x808100000000100000080400000000000080000080a150148080000081a00401 layer3 = true := by
  unfold covered
  rw [show gather 0x808100000000100000080400000000000080000080a150148080000081a00401 layer3 = 0xd5bdd5d5b92bf5b5bdbfd5d529223529d5fd4454fdff54d5ddff4454ffabd5dd by decide +kernel]
  rw [show keys 0x808100000000100000080400000000000080000080a150148080000081a00401 = [0, 10, 21, 23, 24, 31, 55, 63, 66, 68, 76, 78, 80, 85, 87, 95, 119, 170, 179, 204, 240, 247, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_41 : covered 0x8405008405009000040004000000000000000000005000500085000000a000a1 layer3 = true := by
  unfold covered
  rw [show gather 0x8405008405009000040004000000000000000000005000500085000000a000a1 layer3 = 0xd5ffd5ffff3fffffbf2dffff2f2abfaa44dd0000fdfd50f5dcff54fdfdfffcff by decide +kernel]
  rw [show keys 0x8405008405009000040004000000000000000000005000500085000000a000a1 = [0, 5, 7, 21, 23, 48, 50, 55, 68, 70, 84, 86, 170, 186, 204, 207, 216, 218, 226, 231, 240, 242, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_42 : covered 0x942140053500f000080004000000000000000000000000000005005400a50005 layer3 = true := by
  unfold covered
  rw [show gather 0x942140053500f000080004000000000000000000000000000005005400a50005 layer3 = 0xfdfff5ffffbfffffbf0fff052f0aaf0000000000f0f500f455ff55fdf5fff5ff by decide +kernel]
  rw [show keys 0x942140053500f000080004000000000000000000000000000005005400a50005 = [0, 2, 16, 18, 21, 23, 34, 36, 38, 48, 50, 170, 187, 204, 205, 206, 207, 216, 218, 220, 221, 224, 226, 238, 240, 245, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_43 : covered 0x840100840000100004000400000000000000000000a000100084000080a10001 layer3 = true := by
  unfold covered
  rw [show gather 0x840100840000100004000400000000000000000000a000100084000080a10001 layer3 = 0xd5bfd5ddbd3ff5f5bd2fd5fdbf2bb5a304cd0014f4ff54f5c5fd04d4fdbfd5bd by decide +kernel]
  rw [show keys 0x840100840000100004000400000000000000000000a000100084000080a10001 = [0, 16, 21, 23, 31, 50, 55, 68, 85, 87, 170, 186, 204, 226, 231, 240, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_44 : covered 0x8401001401001000810014040000000000000000000000100000000091800001 layer3 = true := by
  unfold covered
  rw [show gather 0x8401001401001000810014040000000000000000000000100000000091800001 layer3 = 0xf5bff5fdbf2bf5b1ffbffdfd3f2af52114fd4054fdffddfdddfd54d4fdbfddbd by decide +kernel]
  rw [show keys 0x8401001401001000810014040000000000000000000000100000000091800001 = [0, 23, 24, 28, 31, 68, 162, 170, 172, 184, 191, 204, 216, 226, 228, 240, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_45 : covered 0x8809141108001000080015000000000000000000000000000000000089881411 layer3 = true := by
  unfold covered
  rw [show gather 0x8809141108001000080015000000000000000000000000000000000089881411 layer3 = 0xddb9559dbb2bff37bd2bdd9dab2aff1588a95414a8fd5454fdff54dcfdbbdd9d by decide +kernel]
  rw [show keys 0x8809141108001000080015000000000000000000000000000000000089881411 = [0, 4, 10, 12, 19, 23, 24, 27, 31, 168, 170, 172, 187, 204, 219, 224, 228, 234, 236, 240, 243, 251, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_46 : covered 0x94094488000010000800d40000000000000000000000000000c0000000990099 layer3 = true := by
  unfold covered
  rw [show gather 0x94094488000010000800d40000000000000000000000000000c0000000990099 layer3 = 0xddffddffff33ff33ff1fffdf1b02bb2240cc0000ddffdcdcd5ff44fcfffffdff by decide +kernel]
  rw [show keys 0x94094488000010000800d40000000000000000000000000000c0000000990099 = [0, 3, 4, 7, 16, 19, 20, 23, 54, 55, 170, 172, 174, 175, 187, 204, 227, 231, 234, 238, 240, 243, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_47 : covered 0x902140000000100000004400000000000000000000a100040080001480a84005 layer3 = true := by
  unfold covered
  rw [show gather 0x902140000000100000004400000000000000000000a100040080001480a84005 layer3 = 0xf5bf55ddbf3fd555bf3fd5ddaf0a752354ff4054fdff54d5ffff5455ffbbd4fd by decide +kernel]
  rw [show keys 0x902140000000100000004400000000000000000000a100040080001480a84005 = [0, 2, 14, 19, 21, 23, 31, 34, 36, 55, 66, 80, 85, 87, 170, 174, 204, 238, 240, 245, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_48 : covered 0x940914840c009401080084000000010000000000000000000080000081811001 layer3 = true := by
  unfold covered
  rw [show gather 0x940914840c009401080084000000010000000000000000000080000081811001 layer3 = 0xfdbff5ffffafffbfbf1bff9dbf0bbf8b40c50014dcfddcdcd5ff55fdffbffdbd by decide +kernel]
  rw [show keys 0x940914840c009401080084000000010000000000000000000080000081811001 = [0, 12, 16, 23, 24, 31, 55, 136, 170, 175, 187, 192, 202, 204, 207, 218, 219, 226, 231, 234, 236, 240, 243, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_49 : covered 0x9109040401001000990004140000000000000000008800040080000080880001 layer3 = true := by
  unfold covered
  rw [show gather 0x9109040401001000990004140000000000000000008800040080000080880001 layer3 = 0xddbf55dd9f0bdd9dffbfdddd1f0add9944fd0054fdffdcddccfd00dcfdbbdc9d by decide +kernel]
  rw [show keys 0x9109040401001000990004140000000000000000008800040080000080880001 = [0, 19, 23, 31, 55, 66, 83, 87, 162, 164, 170, 184, 187, 188, 191, 204, 216, 226, 234, 240, 243, 248, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_50 : covered 0xd00540d4110010000500040000000000000000000040000000c0000000890089 layer3 = true := by
  unfold covered
  rw [show gather 0xd00540d4110010000500040000000000000000000040000000c0000000890089 layer3 = 0xd5ffd5ffff3fffffff0fffdf1f001f0000c00000fdfddcfc50ff50fcfffffcff by decide +kernel]
  rw [show keys 0xd00540d4110010000500040000000000000000000040000000c0000000890089 = [0, 3, 7, 16, 19, 23, 54, 55, 86, 170, 184, 186, 204, 216, 220, 226, 228, 230, 231, 238, 240, 242, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check2_51 : covered 0xd40540c0110010001100840000000000000000000050000000c0000000810081 layer3 = true := by
  unfold covered
  rw [show gather 0xd40540c0110010001100840000000000000000000050000000c0000000810081 layer3 = 0xd5ffd5ffff0fff1fff0fffdf1f001f0044fc0000ddfddcdcdcff50fcfffffcff by decide +kernel]
  rw [show keys 0xd40540c0110010001100840000000000000000000050000000c0000000810081 = [0, 7, 16, 23, 54, 55, 84, 86, 170, 175, 184, 188, 204, 216, 220, 230, 231, 238, 240, 242, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

theorem cover2 : (layers 2).all (fun a => covered a (layers 3)) = true := by
  change (layer2.all (fun a => covered a layer3)) = true
  simp only [layer2, List.all_cons, List.all_nil, check2_0, check2_1, check2_2, check2_3, check2_4, check2_5, check2_6, check2_7, check2_8, check2_9, check2_10, check2_11, check2_12, check2_13, check2_14, check2_15, check2_16, check2_17, check2_18, check2_19, check2_20, check2_21, check2_22, check2_23, check2_24, check2_25, check2_26, check2_27, check2_28, check2_29, check2_30, check2_31, check2_32, check2_33, check2_34, check2_35, check2_36, check2_37, check2_38, check2_39, check2_40, check2_41, check2_42, check2_43, check2_44, check2_45, check2_46, check2_47, check2_48, check2_49, check2_50, check2_51, Bool.true_and]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_0 : covered 0x95bf50553f0050553f0055550000050000ff0054f0ff005400ff0054acaa5455 layer4 = true := by
  unfold covered
  rw [show gather 0x95bf50553f0050553f0055550000050000ff0054f0ff005400ff0054acaa5455 layer4 = 0xffffd5ffffffffffffffffffbfaaffffffff55fdfffffdfffffffdfffffffdff by decide +kernel]
  rw [show keys 0x95bf50553f0050553f0055550000050000ff0054f0ff005400ff0054acaa5455 = [0, 2, 4, 6, 10, 12, 14, 17, 19, 21, 23, 26, 27, 29, 31, 34, 36, 38, 48, 49, 50, 51, 52, 53, 54, 55, 66, 68, 70, 80, 81, 82, 83, 84, 85, 86, 87, 92, 93, 94, 95, 98, 100, 102, 112, 113, 114, 115, 116, 117, 118, 119, 136, 138, 160, 162, 164, 166, 168, 170, 172, 174, 184, 185, 186, 187, 188, 189, 192, 194, 196, 198, 204, 206, 216, 217, 218, 219, 220, 221, 224, 226, 228, 230, 236, 238, 240, 241, 242, 243, 244, 245, 247, 248, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_1 : covered 0xd4bd40c09903d5153d08c4000000000044fc0000ddfd5454ccfd0054fda9d49d layer4 = true := by
  unfold covered
  rw [show gather 0xd4bd40c09903d5153d08c4000000000044fc0000ddfd5454ccfd0054fda9d49d layer4 = 0xffffd5ffffffffffffbfffff3f2bffbffdff54fcfffffdfdfffffcfdfffffdff by decide +kernel]
  rw [show keys 0xd4bd40c09903d5153d08c4000000000044fc0000ddfd5454ccfd0054fda9d49d = [0, 2, 3, 4, 7, 10, 12, 14, 15, 16, 19, 21, 23, 24, 26, 27, 28, 29, 30, 31, 34, 36, 38, 48, 50, 51, 52, 53, 54, 55, 58, 59, 62, 63, 66, 68, 70, 74, 76, 78, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 114, 115, 116, 117, 118, 119, 122, 126, 170, 174, 175, 179, 184, 186, 187, 188, 189, 192, 194, 196, 200, 202, 204, 206, 207, 208, 209, 216, 219, 220, 223, 230, 231, 238, 240, 242, 243, 244, 245, 247, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_2 : covered 0x85a144c4a5a195952822959d2a223f2a000000000054005001ab54dcababf5bd layer4 = true := by
  unfold covered
  rw [show gather 0x85a144c4a5a195952822959d2a223f2a000000000054005001ab54dcababf5bd layer4 = 0xffffffffffffffffbfbfffffbfabffbfddfd54f4fffff4f5fffffdffffffffff by decide +kernel]
  rw [show keys 0x85a144c4a5a195952822959d2a223f2a000000000054005001ab54dcababf5bd = [0, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 27, 29, 31, 34, 35, 36, 38, 39, 42, 44, 46, 48, 49, 51, 53, 55, 56, 68, 70, 82, 84, 86, 129, 131, 133, 136, 137, 138, 139, 140, 141, 145, 149, 153, 155, 157, 160, 162, 163, 164, 167, 168, 170, 172, 175, 177, 181, 187, 189, 192, 194, 196, 199, 200, 202, 204, 207, 208, 213, 215, 216, 218, 221, 223, 226, 230, 231, 234, 238, 240, 245, 247, 248, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_3 : covered 0xbdabf5a5bfaaf5a52a02a5052a02a500000000000055005405a55555a5a55515 layer4 = true := by
  unfold covered
  rw [show gather 0xbdabf5a5bfaaf5a52a02a5052a02a500000000000055005405a55555a5a55515 layer4 = 0xffffffffffffffffbfbfffffbfabffaf55f55555f5f55555f5ff55ffffffffff by decide +kernel]
  rw [show keys 0xbdabf5a5bfaaf5a52a02a5052a02a500000000000055005405a55555a5a55515 = [0, 2, 4, 8, 10, 12, 14, 16, 18, 21, 23, 24, 26, 29, 31, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 53, 55, 56, 58, 66, 68, 70, 80, 82, 84, 86, 136, 138, 141, 143, 145, 153, 155, 157, 160, 162, 168, 170, 173, 175, 177, 185, 187, 189, 192, 194, 197, 199, 200, 202, 204, 205, 206, 207, 209, 211, 213, 215, 216, 217, 218, 219, 220, 221, 223, 224, 226, 229, 231, 232, 234, 236, 237, 238, 239, 240, 241, 243, 245, 247, 248, 250, 251, 252, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_4 : covered 0xd5ff55ff330333033f0fff0f00000000000000000055005400ff00fcffbffcbd layer4 = true := by
  unfold covered
  rw [show gather 0xd5ff55ff330333033f0fff0f00000000000000000055005400ff00fcffbffcbd layer4 = 0xffffffffffffffffffffffff3f2bffab55ff54fcfffffcfffffffdffffffffff by decide +kernel]
  rw [show keys 0xd5ff55ff330333033f0fff0f00000000000000000055005400ff00fcffbffcbd = [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 66, 68, 70, 80, 82, 84, 86, 160, 161, 162, 163, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 184, 185, 186, 187, 188, 189, 192, 193, 200, 201, 204, 205, 208, 209, 216, 217, 220, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_5 : covered 0x95bf54549d0f5405330355110202550100bf00549daf5404bfbb5415aaaa5405 layer4 = true := by
  unfold covered
  rw [show gather 0x95bf54549d0f5405330355110202550100bf00549daf5404bfbb5415aaaa5405 layer4 = 0xffff55ffffbfddffffbffdffbfabffffffff55fdffffddfdfffffdfdffbffdff by decide +kernel]
  rw [show keys 0x95bf54549d0f5405330355110202550100bf00549daf5404bfbb5415aaaa5405 = [0, 2, 10, 12, 14, 17, 19, 21, 23, 25, 27, 29, 31, 32, 34, 36, 42, 44, 46, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 63, 66, 74, 76, 78, 80, 81, 82, 83, 85, 87, 88, 90, 91, 92, 95, 98, 100, 102, 112, 113, 114, 115, 116, 117, 119, 128, 136, 138, 140, 142, 145, 153, 160, 164, 168, 170, 172, 174, 176, 177, 184, 185, 188, 189, 192, 194, 202, 204, 206, 208, 209, 210, 211, 216, 218, 219, 220, 223, 226, 228, 230, 234, 236, 238, 240, 241, 242, 243, 244, 245, 247, 248, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_6 : covered 0x949d40c43d0fd5d53c0dc4d4080a80aa44dd0000fdfd5054ccfd4054fdaad0ad layer4 = true := by
  unfold covered
  rw [show gather 0x949d40c43d0fd5d53c0dc4d4080a80aa44dd0000fdfd5054ccfd4054fdaad0ad layer4 = 0xfdffd5ffffffffffffffffffbfaffffffdff54fdfffffdfdfffffcfdfffffdff by decide +kernel]
  rw [show keys 0x949d40c43d0fd5d53c0dc4d4080a80aa44dd0000fdfd5054ccfd4054fdaad0ad = [0, 2, 3, 5, 7, 12, 14, 15, 17, 19, 21, 23, 24, 26, 27, 28, 29, 30, 31, 34, 36, 38, 46, 48, 50, 51, 52, 53, 54, 55, 58, 59, 62, 63, 66, 68, 70, 76, 78, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 112, 114, 115, 116, 118, 119, 122, 126, 129, 131, 133, 135, 143, 145, 147, 155, 162, 164, 166, 167, 170, 174, 175, 176, 178, 179, 186, 187, 188, 189, 192, 194, 196, 198, 199, 200, 202, 204, 206, 207, 208, 209, 210, 211, 216, 218, 219, 220, 221, 226, 230, 231, 238, 240, 242, 243, 244, 247, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_7 : covered 0x953f55550f0a5500bf3f55550f0a550000f50054f5ff545500f50054f5aa5405 layer4 = true := by
  unfold covered
  rw [show gather 0x953f55550f0a5500bf3f55550f0a550000f50054f5ff545500f50054f5aa5405 layer4 = 0xfffff5ffffbfffffffffffffffafffffffff55fdfffffdffffff55fdfffffdff by decide +kernel]
  rw [show keys 0x953f55550f0a5500bf3f55550f0a550000f50054f5ff545500f50054f5aa5405 = [0, 2, 10, 12, 14, 17, 19, 21, 23, 24, 26, 28, 29, 30, 31, 34, 36, 38, 48, 50, 52, 53, 54, 55, 64, 66, 68, 70, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 98, 100, 102, 112, 114, 116, 117, 118, 119, 136, 138, 140, 142, 145, 147, 152, 153, 154, 155, 160, 162, 164, 166, 168, 170, 172, 174, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 191, 200, 202, 204, 206, 209, 211, 216, 217, 218, 219, 224, 226, 228, 230, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 248, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_8 : covered 0x94bd40800001d0153f3f440c0302bf2b008c000090bd40d48c9d0044ababbcbd layer4 = true := by
  unfold covered
  rw [show gather 0x94bd40800001d0153f3f440c0302bf2b008c000090bd40d48c9d0044ababbcbd layer4 = 0xffffd5ffffffffffffffffffbfabffbfddff54fcfffffcfdfffffcfdffbfffff by decide +kernel]
  rw [show keys 0x94bd40800001d0153f3f440c0302bf2b008c000090bd40d48c9d0044ababbcbd = [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 15, 16, 17, 19, 21, 23, 24, 25, 27, 29, 31, 34, 38, 48, 50, 51, 52, 55, 58, 59, 63, 66, 68, 70, 71, 78, 80, 82, 83, 84, 85, 87, 92, 95, 114, 115, 119, 128, 129, 131, 133, 136, 137, 138, 139, 140, 141, 143, 145, 152, 153, 162, 163, 170, 174, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 192, 194, 196, 204, 206, 207, 208, 231, 238, 240, 242, 243, 244, 245, 247, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_9 : covered 0x842d54548c285405ad2b54042d2a550584ad50548cad5054adaf5014adaa5005 layer4 = true := by
  unfold covered
  rw [show gather 0x842d54548c285405ad2b54042d2a550584ad50548cad5054adaf5014adaa5005 layer4 = 0xffffd5fdffbfffffffbffdfdffafffffffffd5fdfffffdfdfffffdfdffaffdfd by decide +kernel]
  rw [show keys 0x842d54548c285405ad2b54042d2a550584ad50548cad5054adaf5014adaa5005 = [0, 2, 12, 14, 17, 19, 21, 23, 24, 26, 27, 29, 31, 34, 36, 44, 46, 48, 49, 50, 51, 53, 55, 56, 58, 59, 61, 63, 66, 68, 70, 76, 78, 80, 82, 83, 85, 87, 90, 91, 95, 98, 100, 102, 108, 110, 112, 114, 115, 117, 119, 122, 127, 128, 130, 136, 138, 140, 142, 145, 147, 149, 152, 154, 155, 157, 162, 170, 172, 174, 176, 177, 179, 181, 184, 186, 187, 189, 191, 192, 194, 202, 204, 206, 211, 213, 218, 219, 223, 226, 228, 230, 234, 236, 238, 240, 242, 243, 245, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_10 : covered 0xa1ab1414abab1515abab1414abaa150581ab1014abab1014abab1014abaa1005 layer4 = true := by
  unfold covered
  rw [show gather 0xa1ab1414abab1515abab1414abaa150581ab1014abab1014abab1014abaa1005 layer4 = 0xbfbf55fdbfbfffffbfbffdfdbfafffffffff55fdfffff5fdfffff5fdffaff5fd by decide +kernel]
  rw [show keys 0xa1ab1414abab1515abab1414abaa150581ab1014abab1014abab1014abaa1005 = [0, 2, 12, 17, 19, 21, 23, 24, 25, 27, 29, 31, 34, 36, 44, 48, 49, 51, 53, 55, 56, 57, 59, 61, 63, 66, 68, 76, 80, 81, 83, 85, 87, 88, 89, 91, 93, 95, 98, 100, 108, 112, 113, 115, 117, 119, 120, 127, 128, 130, 136, 138, 140, 145, 147, 149, 151, 152, 153, 155, 157, 159, 162, 164, 170, 172, 176, 177, 179, 181, 183, 184, 185, 187, 189, 191, 192, 194, 196, 200, 202, 204, 208, 209, 211, 213, 215, 216, 217, 219, 221, 223, 226, 228, 234, 236, 240, 241, 243, 245, 247, 248, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_11 : covered 0x90294484b929d49db929c49db92ad5ab00880004808800848c890094bdaa54b9 layer4 = true := by
  unfold covered
  rw [show gather 0x90294484b929d49db929c49db92ad5ab00880004808800848c890094bdaa54b9 layer4 = 0xfdbfddfdffbffdffffbffdffffbbffffddff54fdffffdcfdfffffcfdffbffdff by decide +kernel]
  rw [show keys 0x90294484b929d49db929c49db92ad5ab00880004808800848c890094bdaa54b9 = [0, 3, 4, 5, 7, 10, 12, 14, 17, 19, 21, 23, 24, 26, 27, 28, 29, 31, 34, 36, 39, 48, 51, 55, 58, 59, 63, 66, 71, 83, 87, 95, 98, 115, 119, 128, 129, 131, 133, 135, 136, 138, 140, 142, 143, 145, 147, 149, 152, 155, 156, 157, 159, 160, 162, 163, 164, 167, 170, 174, 175, 176, 179, 181, 184, 187, 188, 189, 191, 192, 194, 195, 196, 199, 202, 204, 206, 207, 208, 211, 213, 216, 219, 220, 221, 223, 226, 231, 234, 238, 240, 243, 245, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_12 : covered 0x942d5404bc2dd48dbc2f5404bd2ad589008c4004808cc08480af4004bdaad089 layer4 = true := by
  unfold covered
  rw [show gather 0x942d5404bc2dd48dbc2f5404bd2ad589008c4004808cc08480af4004bdaad089 layer4 = 0xfdbfddfdffbfffffffbffdffffbfffffddffd4fdfffffcfdfffffcfdffbffdff by decide +kernel]
  rw [show keys 0x942d5404bc2dd48dbc2f5404bd2ad589008c4004808cc08480af4004bdaad089 = [0, 3, 7, 12, 14, 15, 17, 19, 21, 23, 24, 26, 27, 28, 29, 31, 34, 46, 48, 49, 50, 51, 53, 55, 63, 66, 71, 78, 79, 82, 83, 87, 95, 98, 110, 114, 115, 119, 128, 131, 135, 136, 138, 140, 142, 143, 145, 147, 149, 152, 154, 155, 156, 157, 159, 162, 170, 172, 174, 176, 177, 178, 179, 181, 186, 187, 188, 189, 191, 192, 194, 195, 199, 202, 204, 206, 207, 208, 210, 211, 213, 218, 219, 220, 221, 223, 226, 234, 236, 238, 240, 242, 243, 245, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_13 : covered 0x94891490a00ab5b19c891490a80ab5a114915014818150149491501481815005 layer4 = true := by
  unfold covered
  rw [show gather 0x94891490a00ab5b19c891490a80ab5a114915014818150149491501481815005 layer4 = 0xfdbff5ffbfbfffffffbffdffbfafffbfd5ff55fdfffffdfdfffffdfdffbffdfd by decide +kernel]
  rw [show keys 0x94891490a00ab5b19c891490a80ab5a114915014818150149491501481815005 = [0, 2, 12, 14, 16, 23, 24, 31, 34, 36, 44, 46, 48, 52, 55, 58, 60, 63, 66, 68, 76, 78, 80, 87, 88, 95, 98, 100, 108, 110, 112, 116, 119, 122, 124, 128, 133, 135, 136, 138, 140, 141, 143, 145, 147, 155, 157, 159, 164, 167, 170, 172, 176, 179, 183, 186, 187, 188, 191, 192, 196, 197, 199, 200, 202, 204, 205, 207, 209, 211, 221, 223, 228, 231, 234, 236, 240, 243, 247, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_14 : covered 0x84a95495ac2154b5ad2355b5a92205a0000100150001001505a1541505a01415 layer4 = true := by
  unfold covered
  rw [show gather 0x84a95495ac2154b5ad2355b5a92205a0000100150001001505a1541505a01415 layer4 = 0xfdbff5ffffbff5ffffbff5ffbfabf5ff55ff55fdffffd5fdffffd5fdffafd5ff by decide +kernel]
  rw [show keys 0x84a95495ac2154b5ad2355b5a92205a0000100150001001505a1541505a01415 = [0, 2, 4, 10, 12, 21, 23, 24, 26, 32, 34, 36, 42, 44, 46, 48, 53, 55, 56, 58, 64, 66, 68, 80, 96, 98, 100, 112, 133, 135, 136, 138, 145, 149, 152, 155, 157, 159, 160, 162, 164, 165, 167, 168, 170, 172, 174, 176, 177, 181, 184, 186, 187, 189, 191, 192, 194, 196, 197, 199, 202, 204, 206, 208, 213, 218, 219, 221, 223, 224, 226, 228, 231, 234, 236, 238, 240, 243, 245, 247, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_15 : covered 0x94091485bc0994859d099585bd0b95810085001494a514140085001495a11405 layer4 = true := by
  unfold covered
  rw [show gather 0x94091485bc0994859d099585bd0b95810085001494a514140085001495a11405 layer4 = 0xfdbff5ffffbfffffffbfffffffafffbfddfdd5fdfffffdfdfdffddfdffbffdbd by decide +kernel]
  rw [show keys 0x94091485bc0994859d099585bd0b95810085001494a514140085001495a11405 = [0, 2, 10, 12, 16, 21, 23, 24, 26, 28, 31, 34, 36, 48, 50, 55, 66, 68, 74, 76, 80, 82, 85, 87, 90, 92, 95, 98, 100, 112, 114, 119, 128, 135, 136, 138, 140, 143, 144, 145, 147, 152, 154, 155, 156, 157, 159, 160, 162, 167, 168, 170, 172, 175, 176, 179, 184, 186, 187, 188, 191, 192, 194, 199, 202, 204, 207, 208, 211, 218, 219, 220, 221, 223, 224, 226, 231, 234, 236, 240, 243, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_16 : covered 0x80a10000a0a11015a8285555282895910091000080a110148888445488a89595 layer4 = true := by
  unfold covered
  rw [show gather 0x80a10000a0a11015a8285555282895910091000080a110148888445488a89595 layer4 = 0xfdff55fdbfbffdffbfbfffffbfabffffddfd54f5fffff4fdfffffdfdffbbfdfd by decide +kernel]
  rw [show keys 0x80a10000a0a11015a8285555282895910091000080a110148888445488a89595 = [0, 2, 4, 7, 8, 10, 12, 15, 19, 21, 23, 27, 31, 34, 36, 38, 42, 46, 51, 55, 59, 63, 66, 68, 76, 80, 85, 87, 95, 112, 116, 119, 128, 132, 135, 136, 138, 140, 143, 147, 149, 155, 157, 160, 162, 164, 166, 168, 170, 172, 174, 179, 181, 187, 189, 191, 192, 194, 196, 204, 208, 213, 215, 221, 223, 240, 245, 247, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_17 : covered 0x88295415a8295415a92b5515a92a551588a95414a8a95414a9ab5414a9aa5415 layer4 = true := by
  unfold covered
  rw [show gather 0x88295415a8295415a92b5515a92a551588a95414a8a95414a9ab5414a9aa5415 layer4 = 0xffbfd5ddffbfddddffbfddddffabddddffffd5ddffffddddffffddddffabdddd by decide +kernel]
  rw [show keys 0x88295415a8295415a92b5515a92a551588a95414a8a95414a9ab5414a9aa5415 = [0, 2, 4, 10, 12, 14, 17, 19, 21, 23, 24, 27, 29, 31, 34, 36, 42, 44, 46, 48, 49, 51, 53, 55, 56, 59, 61, 63, 66, 68, 74, 76, 78, 80, 83, 85, 87, 91, 93, 95, 98, 100, 106, 108, 110, 112, 115, 117, 119, 123, 127, 128, 130, 132, 136, 138, 140, 142, 145, 147, 149, 152, 155, 157, 159, 160, 162, 164, 168, 170, 172, 174, 176, 177, 179, 181, 184, 187, 189, 191, 192, 194, 196, 202, 204, 206, 208, 211, 213, 219, 221, 223, 224, 226, 228, 234, 236, 238, 240, 243, 245, 251, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_18 : covered 0x81ab1515a1aa1515abab1515abaa150501a11414a1a11415a1a11415a1a01415 layer4 = true := by
  unfold covered
  rw [show gather 0x81ab1515a1aa1515abab1515abaa150501a11414a1a11415a1a11415a1a01415 layer4 = 0xbfbff5ffbfbff5ffbfbff5ffbfabffffffff55fdfffff5fdffff55fdffaffdfd by decide +kernel]
  rw [show keys 0x81ab1515a1aa1515abab1515abaa150501a11414a1a11415a1a11415a1a01415 = [0, 2, 4, 10, 12, 21, 23, 24, 29, 31, 32, 34, 36, 42, 44, 48, 53, 55, 56, 61, 63, 64, 66, 68, 74, 76, 80, 85, 87, 88, 93, 95, 98, 100, 106, 108, 112, 117, 119, 120, 128, 130, 136, 138, 140, 145, 147, 149, 151, 152, 153, 155, 157, 159, 160, 162, 164, 168, 170, 172, 176, 177, 179, 181, 183, 184, 185, 187, 189, 191, 192, 194, 196, 200, 202, 204, 209, 211, 213, 215, 216, 221, 223, 224, 226, 228, 232, 234, 236, 240, 241, 243, 245, 247, 248, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_19 : covered 0x84a9000008281415a9a8c4d52822150984bd000089a954d48ca80054a9aad49d layer4 = true := by
  unfold covered
  rw [show gather 0x84a9000008281415a9a8c4d52822150984bd000089a954d48ca80054a9aad49d layer4 = 0xffffd5fdbfbffdfdffbffdffbfabffbffdff54fcfffffdfdfffffcfdffbffdff by decide +kernel]
  rw [show keys 0x84a9000008281415a9a8c4d52822150984bd000089a954d48ca80054a9aad49d = [0, 2, 3, 4, 7, 10, 12, 14, 15, 17, 19, 21, 23, 24, 27, 29, 31, 34, 36, 38, 51, 53, 55, 58, 59, 63, 66, 68, 70, 71, 74, 76, 78, 80, 83, 85, 87, 88, 91, 95, 112, 114, 115, 116, 117, 119, 122, 127, 128, 131, 136, 138, 140, 145, 149, 155, 157, 160, 162, 164, 166, 167, 170, 174, 175, 179, 181, 183, 184, 187, 189, 191, 192, 194, 196, 202, 204, 211, 213, 219, 240, 243, 245, 247, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_20 : covered 0x80a114b4a0a094b5a9abb5b5282ab5a1048444448081545481811415a1a11415 layer4 = true := by
  unfold covered
  rw [show gather 0x80a114b4a0a094b5a9abb5b5282ab5a1048444448081545481811415a1a11415 layer4 = 0xfdfff5fdbfbffdfdbfbfffffbfabffbfd5ff55fdfdfff5fdfffffdfdffbffdfd by decide +kernel]
  rw [show keys 0x80a114b4a0a094b5a9abb5b5282ab5a1048444448081545481811415a1a11415 = [0, 2, 4, 10, 12, 16, 21, 23, 24, 29, 31, 32, 34, 36, 42, 44, 48, 55, 56, 63, 66, 68, 70, 74, 76, 78, 80, 87, 95, 98, 102, 106, 110, 114, 119, 122, 128, 133, 135, 136, 138, 140, 141, 143, 145, 147, 149, 155, 157, 160, 162, 164, 165, 167, 168, 170, 172, 173, 175, 176, 177, 179, 181, 183, 184, 187, 189, 191, 192, 194, 196, 197, 199, 202, 204, 207, 213, 215, 221, 223, 226, 228, 229, 231, 234, 236, 240, 245, 247, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_21 : covered 0x94994055ab0b1111998955050b021101149d4054b9b915159d8d5414b9aa1515 layer4 = true := by
  unfold covered
  rw [show gather 0x94994055ab0b1111998955050b021101149d4054b9b915159d8d5414b9aa1515 layer4 = 0xffffd5ddbfbfffffffbfddddbfabffffffff55ddfffffdfdffffddddffbffdff by decide +kernel]
  rw [show keys 0x94994055ab0b1111998955050b021101149d4054b9b915159d8d5414b9aa1515 = [0, 2, 4, 8, 10, 12, 17, 19, 21, 23, 24, 27, 28, 29, 31, 34, 36, 42, 44, 46, 48, 50, 51, 55, 56, 58, 59, 60, 63, 64, 66, 68, 72, 74, 76, 80, 83, 84, 85, 87, 88, 91, 92, 93, 95, 98, 100, 102, 110, 112, 114, 115, 116, 119, 122, 124, 128, 136, 140, 145, 152, 153, 155, 160, 162, 168, 170, 172, 174, 176, 179, 183, 184, 187, 188, 191, 192, 196, 200, 204, 208, 209, 211, 216, 217, 219, 221, 223, 224, 226, 228, 230, 238, 240, 243, 244, 247, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_22 : covered 0x919955d58109959d998855dd09089599008800448088008c008800dc89881499 layer4 = true := by
  unfold covered
  rw [show gather 0x919955d58109959d998855dd09089599008800448088008c008800dc89881499 layer4 = 0xddffddffbfbfffffffbfddffbfabffffddff54fdfffffdfdffffdcfdffbbfdfd by decide +kernel]
  rw [show keys 0x919955d58109959d998855dd09089599008800448088008c008800dc89881499 = [0, 3, 4, 7, 10, 12, 19, 23, 24, 27, 31, 34, 35, 36, 38, 39, 51, 55, 66, 67, 71, 83, 87, 95, 98, 102, 115, 119, 128, 131, 132, 135, 136, 138, 140, 143, 147, 152, 155, 160, 162, 163, 164, 166, 167, 168, 170, 172, 174, 179, 183, 184, 187, 188, 191, 192, 194, 195, 196, 199, 200, 202, 204, 207, 208, 211, 216, 223, 224, 226, 228, 230, 231, 232, 234, 236, 238, 240, 243, 244, 247, 248, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_23 : covered 0x850d55952528f5a0ad2d15352d28b5200000000000fd00f500f500d4f5a9d4a5 layer4 = true := by
  unfold covered
  rw [show gather 0x850d55952528f5a0ad2d15352d28b5200000000000fd00f500f500d4f5a9d4a5 layer4 = 0xfdfff5ffffbfffffffffffffffafffbf55ff54fcfffffcffffffd4fdfffffdff by decide +kernel]
  rw [show keys 0x850d55952528f5a0ad2d15352d28b5200000000000fd00f500f500d4f5a9d4a5 = [0, 2, 5, 7, 10, 12, 14, 15, 16, 19, 21, 23, 24, 26, 28, 29, 30, 31, 34, 36, 38, 39, 48, 50, 52, 53, 54, 55, 64, 66, 68, 69, 70, 71, 80, 82, 83, 84, 85, 86, 87, 133, 136, 138, 140, 141, 143, 147, 149, 152, 154, 155, 157, 160, 162, 164, 165, 168, 170, 172, 176, 178, 179, 181, 184, 186, 187, 189, 191, 197, 199, 200, 202, 204, 205, 206, 207, 211, 213, 216, 218, 221, 224, 226, 228, 231, 232, 234, 236, 238, 240, 242, 243, 248, 250, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_24 : covered 0x9d0d440c1909dc1d9909cc1d1100dc0044cc0000cc88448cccdd0054dd89dc9d layer4 = true := by
  unfold covered
  rw [show gather 0x9d0d440c1909dc1d9909cc1d1100dc0044cc0000cc88448cccdd0054dd89dc9d layer4 = 0xffffddffffbffffffffffdffff2bffbfddff54dcffffddfdffffdcddfffffdfd by decide +kernel]
  rw [show keys 0x9d0d440c1909dc1d9909cc1d1100dc0044cc0000cc88448cccdd0054dd89dc9d = [0, 2, 3, 4, 7, 10, 11, 12, 14, 15, 16, 19, 23, 24, 26, 27, 28, 30, 31, 34, 36, 38, 48, 50, 51, 52, 54, 55, 58, 59, 62, 63, 66, 67, 71, 74, 78, 83, 87, 90, 91, 94, 95, 114, 115, 118, 119, 122, 126, 138, 139, 140, 142, 143, 152, 156, 160, 162, 163, 164, 170, 171, 174, 175, 176, 179, 184, 187, 188, 191, 192, 194, 195, 196, 202, 203, 204, 206, 207, 208, 211, 216, 219, 220, 226, 227, 234, 238, 240, 242, 243, 248, 250, 251, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_25 : covered 0x95bf10bfb500b0bf2f0005af0000afaa000000000050005004af04adacabacad layer4 = true := by
  unfold covered
  rw [show gather 0x95bf10bfb500b0bf2f0005af0000afaa000000000050005004af04adacabacad layer4 = 0xffffffffffffffffbfbfffffbfaaffbf55ff54fcf5fff4fdfffffdffffffffff by decide +kernel]
  rw [show keys 0x95bf10bfb500b0bf2f0005af0000afaa000000000050005004af04adacabacad = [0, 2, 3, 5, 7, 10, 11, 13, 15, 16, 17, 19, 21, 23, 26, 27, 29, 31, 32, 34, 35, 37, 39, 42, 48, 49, 50, 51, 53, 55, 58, 68, 70, 84, 86, 129, 131, 133, 135, 136, 137, 138, 139, 141, 143, 160, 161, 162, 163, 165, 167, 168, 170, 184, 185, 186, 187, 189, 192, 193, 194, 195, 196, 197, 199, 204, 205, 207, 216, 218, 220, 221, 223, 224, 225, 226, 227, 228, 229, 231, 236, 240, 241, 242, 243, 244, 245, 247, 248, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_26 : covered 0x943d44ccbd3fdcdd3c2804083d2a1d2a40cc0000c0cc0000ccddc0d4dda9d0a9 layer4 = true := by
  unfold covered
  rw [show gather 0x943d44ccbd3fdcdd3c2804083d2a1d2a40cc0000c0cc0000ccddc0d4dda9d0a9 layer4 = 0xfdffddffffffffffffbfffffffbfffbfddff54fcfffffcfdfffffcfdfffffdff by decide +kernel]
  rw [show keys 0x943d44ccbd3fdcdd3c2804083d2a1d2a40cc0000c0cc0000ccddc0d4dda9d0a9 = [0, 3, 5, 7, 12, 14, 15, 16, 19, 21, 23, 24, 26, 27, 28, 30, 31, 34, 36, 38, 39, 46, 47, 48, 50, 51, 52, 54, 55, 58, 59, 62, 63, 82, 83, 86, 87, 94, 95, 114, 115, 118, 119, 126, 129, 131, 133, 136, 138, 139, 140, 145, 147, 149, 152, 154, 155, 156, 157, 163, 170, 179, 181, 186, 187, 188, 189, 192, 194, 195, 196, 198, 199, 202, 203, 204, 206, 207, 208, 209, 210, 211, 212, 213, 216, 218, 219, 220, 221, 223, 226, 227, 230, 231, 234, 238, 240, 242, 243, 244, 245, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_27 : covered 0xdd9955993b03bb331d09dd990a00aa00000000000055005455dd44dcdd99dd9d layer4 = true := by
  unfold covered
  rw [show gather 0xdd9955993b03bb331d09dd990a00aa00000000000055005455dd44dcdd99dd9d layer4 = 0xffffffffffffffffffffffffbf2bffbb55dd54dcffffddfdddffddffffffffff by decide +kernel]
  rw [show keys 0xdd9955993b03bb331d09dd990a00aa00000000000055005455dd44dcdd99dd9d = [0, 2, 3, 4, 7, 8, 10, 11, 12, 14, 15, 16, 19, 20, 23, 24, 26, 27, 28, 30, 31, 34, 35, 36, 38, 39, 42, 46, 48, 50, 51, 52, 54, 55, 56, 58, 60, 62, 66, 68, 70, 80, 82, 84, 86, 137, 139, 141, 143, 153, 155, 160, 163, 164, 167, 168, 170, 171, 172, 174, 175, 176, 179, 184, 186, 187, 188, 192, 193, 196, 197, 200, 201, 203, 204, 205, 207, 208, 209, 216, 217, 219, 220, 221, 224, 227, 228, 231, 232, 234, 236, 238, 240, 243, 244, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_28 : covered 0xd5f555f5b5b5b5b50000afaf00000000000000000000000005af55fdafabfdfd layer4 = true := by
  unfold covered
  rw [show gather 0xd5f555f5b5b5b5b50000afaf00000000000000000000000005af55fdafabfdfd layer4 = 0xffffffffffffffffbfbfffff3f2affbf55f554f4f5f5f4f4fffffdffffffffff by decide +kernel]
  rw [show keys 0xd5f555f5b5b5b5b50000afaf00000000000000000000000005af55fdafabfdfd = [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 44, 46, 48, 49, 50, 51, 53, 55, 56, 58, 160, 161, 162, 163, 165, 167, 168, 169, 170, 171, 173, 175, 192, 194, 196, 197, 199, 200, 202, 204, 205, 207, 208, 210, 212, 213, 215, 216, 218, 220, 221, 223, 224, 226, 228, 229, 230, 231, 232, 234, 236, 238, 240, 242, 244, 245, 246, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_29 : covered 0x959d555500001111bdbf55550000110055dd4454b1bb5455ddff4454bbaa5455 layer4 = true := by
  unfold covered
  rw [show gather 0x959d555500001111bdbf55550000110055dd4454b1bb5455ddff4454bbaa5455 layer4 = 0xffff55ffbfbfffffffffddffbfaaffffffff55fdfffffdfdffffd5fdfffffdfd by decide +kernel]
  rw [show keys 0x959d555500001111bdbf55550000110055dd4454b1bb5455ddff4454bbaa5455 = [0, 2, 4, 6, 10, 12, 14, 17, 19, 21, 23, 24, 25, 27, 28, 29, 31, 34, 36, 38, 42, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 66, 68, 70, 74, 76, 78, 80, 81, 83, 84, 85, 87, 88, 92, 93, 95, 98, 100, 102, 106, 110, 112, 114, 115, 116, 118, 119, 120, 122, 124, 126, 136, 140, 160, 162, 164, 166, 168, 170, 172, 174, 176, 177, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 191, 192, 196, 200, 204, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 243, 244, 247, 248, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_30 : covered 0xd43dd0dcbc3dd0dd3d3b1c193d001d0040c00000c0cc00c440b10090d4a9d489 layer4 = true := by
  unfold covered
  rw [show gather 0xd43dd0dcbc3dd0dd3d3b1c193d001d0040c00000c0cc00c440b10090d4a9d489 layer4 = 0xfdfffdffffffffffffbfffffff3fffbfddffd4fcfdfffcfdfffffcfffffffdff by decide +kernel]
  rw [show keys 0xd43dd0dcbc3dd0dd3d3b1c193d001d0040c00000c0cc00c440b10090d4a9d489 = [0, 3, 7, 10, 12, 14, 15, 16, 19, 21, 23, 26, 28, 30, 31, 36, 39, 48, 52, 53, 55, 62, 66, 70, 71, 82, 83, 86, 87, 94, 95, 118, 119, 126, 136, 138, 139, 140, 152, 154, 155, 156, 157, 160, 163, 164, 170, 171, 172, 176, 177, 179, 180, 181, 184, 186, 187, 188, 189, 192, 194, 195, 196, 198, 199, 204, 206, 207, 208, 210, 211, 212, 213, 218, 219, 220, 221, 223, 226, 227, 228, 230, 231, 236, 238, 239, 240, 242, 243, 244, 245, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_31 : covered 0xd5ffc4ccff00ff333f008c0000000000000000000000000055fd44ccfdb9fcfd layer4 = true := by
  unfold covered
  rw [show gather 0xd5ffc4ccff00ff333f008c0000000000000000000000000055fd44ccfdb9fcfd layer4 = 0xffffffffffffffffff3fffff3f2affbbddfd54fcfdfdfcfcfdfffdffffffffff by decide +kernel]
  rw [show keys 0xd5ffc4ccff00ff333f008c0000000000000000000000000055fd44ccfdb9fcfd = [0, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 34, 35, 38, 39, 42, 46, 48, 50, 51, 52, 53, 54, 55, 56, 58, 60, 62, 170, 171, 175, 184, 185, 186, 187, 188, 189, 192, 193, 196, 197, 200, 201, 202, 203, 204, 205, 206, 207, 216, 217, 218, 219, 220, 221, 222, 223, 226, 227, 230, 231, 234, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_32 : covered 0x94a5c0c43121f5b52d0d84042102252104840000b4b5545485850404a5a10505 layer4 = true := by
  unfold covered
  rw [show gather 0x94a5c0c43121f5b52d0d84042102252104840000b4b5545485850404a5a10505 layer4 = 0xfdfff5fdffffffffbfbffdfdbfabffbffdfd55d5fdfdfdfdfdffddddffbfffff by decide +kernel]
  rw [show keys 0x94a5c0c43121f5b52d0d84042102252104840000b4b5545485850404a5a10505 = [0, 2, 8, 10, 16, 21, 23, 24, 26, 29, 31, 34, 42, 48, 50, 55, 56, 58, 63, 66, 68, 70, 74, 76, 78, 80, 82, 84, 85, 87, 90, 92, 93, 95, 114, 119, 122, 128, 133, 136, 138, 141, 145, 152, 157, 162, 170, 175, 176, 178, 179, 184, 186, 187, 189, 192, 194, 196, 197, 199, 200, 202, 204, 205, 206, 207, 208, 213, 216, 220, 221, 226, 230, 231, 238, 239, 240, 242, 245, 247, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_33 : covered 0x943dd0b43d2ff4a5bf3fb4353f2ab52040c00040c080000050f50054f5a10001 layer4 = true := by
  unfold covered
  rw [show gather 0x943dd0b43d2ff4a5bf3fb4353f2ab52040c00040c080000050f50054f5a10001 layer4 = 0xfffffdffffbfffffffffffffffbfffbfd5fd55fdfdfffdfdfffffdfdfffffdff by decide +kernel]
  rw [show keys 0x943dd0b43d2ff4a5bf3fb4353f2ab52040c00040c080000050f50054f5a10001 = [0, 16, 21, 23, 24, 26, 28, 29, 30, 31, 34, 36, 38, 48, 50, 52, 53, 54, 55, 60, 62, 87, 94, 95, 102, 118, 119, 126, 133, 136, 138, 140, 141, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 162, 164, 165, 170, 172, 173, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 191, 192, 194, 197, 199, 202, 204, 205, 206, 207, 208, 209, 210, 211, 213, 216, 218, 219, 220, 221, 226, 228, 229, 231, 236, 238, 239, 240, 242, 243, 244, 245, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_34 : covered 0xd53fd5ffff0fff0f3f00ff000f000f00000000000055005450f550f4f5adf4ad layer4 = true := by
  unfold covered
  rw [show gather 0xd53fd5ffff0fff0f3f00ff000f000f00000000000055005450f550f4f5adf4ad layer4 = 0xffffffffffffffffff3fffffff2fffaf55fd54fcfdfffcfdfdfffdffffffffff by decide +kernel]
  rw [show keys 0xd53fd5ffff0fff0f3f00ff000f000f00000000000055005450f550f4f5adf4ad = [0, 2, 3, 5, 7, 10, 12, 13, 14, 15, 16, 18, 19, 21, 23, 24, 26, 28, 29, 30, 31, 34, 36, 37, 38, 39, 44, 46, 48, 50, 52, 53, 54, 55, 60, 62, 66, 68, 70, 80, 82, 84, 86, 136, 137, 138, 139, 152, 153, 154, 155, 168, 169, 170, 171, 172, 173, 174, 175, 184, 185, 186, 187, 188, 189, 192, 193, 194, 195, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 239, 240, 241, 242, 243, 244, 245, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_35 : covered 0xffff44ccaa009d9d3b2a9d9d00000000000000000000000055ab0054ffab54fd layer4 = true := by
  unfold covered
  rw [show gather 0xffff44ccaa009d9d3b2a9d9d00000000000000000000000055ab0054ffab54fd layer4 = 0xffffffffffffffffffbfffff3f2affbfddff0000ffff54dcffff55ffffffffff by decide +kernel]
  rw [show keys 0xffff44ccaa009d9d3b2a9d9d00000000000000000000000055ab0054ffab54fd = [0, 2, 3, 4, 5, 6, 7, 10, 12, 14, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 38, 48, 49, 51, 53, 55, 56, 58, 60, 62, 160, 162, 163, 164, 167, 168, 170, 171, 172, 175, 177, 179, 181, 184, 185, 187, 188, 189, 192, 194, 195, 196, 199, 200, 202, 203, 204, 207, 217, 219, 221, 223, 226, 227, 230, 231, 234, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_36 : covered 0xd435c0d53535f0f50d0d04050f00050000000000f0f000f040f500d4f4af00ad layer4 = true := by
  unfold covered
  rw [show gather 0xd435c0d53535f0f50d0d04050f00050000000000f0f000f040f500d4f4af00ad layer4 = 0xfffff5ffffffffffffffffffff2fffaff4ff50fcfdfff5fdfffffcfffffffdff by decide +kernel]
  rw [show keys 0xd435c0d53535f0f50d0d04050f00050000000000f0f000f040f500d4f4af00ad = [0, 2, 3, 5, 7, 16, 17, 18, 19, 21, 23, 26, 28, 29, 30, 31, 34, 36, 38, 39, 48, 50, 52, 53, 54, 55, 62, 68, 69, 70, 71, 84, 85, 86, 87, 92, 93, 94, 95, 136, 138, 152, 153, 154, 155, 160, 162, 170, 176, 178, 179, 184, 186, 187, 192, 194, 196, 197, 198, 199, 204, 205, 206, 207, 208, 210, 212, 213, 216, 218, 220, 221, 224, 226, 228, 230, 231, 238, 239, 240, 242, 244, 245, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_37 : covered 0xb52ff0f53f0af501bf0ff5050f0a0500000000005010005050550054f5a50005 layer4 = true := by
  unfold covered
  rw [show gather 0xb52ff0f53f0af501bf0ff5050f0a0500000000005010005050550054f5a50005 layer4 = 0xfffff5ffffbfffffffffffffffafffaf55f555f5f5fff5fdffff55fdfffff5ff by decide +kernel]
  rw [show keys 0xb52ff0f53f0af501bf0ff5050f0a0500000000005010005050550054f5a50005 = [0, 2, 16, 18, 21, 23, 24, 26, 28, 29, 30, 31, 34, 36, 38, 48, 50, 52, 54, 60, 62, 68, 70, 84, 92, 94, 136, 138, 145, 147, 152, 153, 154, 155, 160, 162, 168, 170, 172, 173, 174, 175, 176, 177, 178, 179, 184, 185, 186, 187, 188, 189, 191, 192, 200, 202, 204, 205, 206, 207, 209, 211, 216, 217, 218, 219, 220, 221, 224, 226, 228, 229, 230, 231, 236, 237, 238, 239, 240, 241, 242, 243, 245, 248, 250, 252, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_38 : covered 0x943f44cc303310110c0fd4dd0002302200cc0000c0ff40d400dd0054dcbbd4bd layer4 = true := by
  unfold covered
  rw [show gather 0x943f44cc303310110c0fd4dd0002302200cc0000c0ff40d400dd0054dcbbd4bd layer4 = 0xfdffddffffffffffffffffffffabffbbddff54fcfffffcfffffffcfdffffffff by decide +kernel]
  rw [show keys 0x943f44cc303310110c0fd4dd0002302200cc0000c0ff40d400dd0054dcbbd4bd = [0, 2, 3, 4, 5, 7, 10, 12, 14, 15, 16, 17, 19, 20, 21, 23, 26, 27, 28, 30, 31, 34, 36, 38, 48, 50, 51, 52, 54, 55, 66, 68, 70, 71, 78, 80, 81, 82, 83, 84, 85, 86, 87, 94, 95, 114, 115, 118, 119, 129, 133, 140, 141, 145, 160, 162, 163, 164, 166, 167, 170, 172, 174, 175, 176, 177, 178, 179, 186, 187, 192, 196, 204, 208, 209, 212, 213, 220, 221, 226, 227, 230, 231, 234, 238, 240, 241, 242, 243, 244, 245, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_39 : covered 0x959d54dc0d01dd111d11dc100100110040c00000ccccccccc0c0000099999c99 layer4 = true := by
  unfold covered
  rw [show gather 0x959d54dc0d01dd111d11dc100100110040c00000ccccccccc0c0000099999c99 layer4 = 0xddffddffffffffffffffffffbf2bffbbddff54fcfffffdfdfffffcfcfffffdfd by decide +kernel]
  rw [show keys 0x959d54dc0d01dd111d11dc100100110040c00000ccccccccc0c0000099999c99 = [0, 3, 4, 7, 10, 11, 12, 15, 16, 19, 20, 23, 24, 27, 28, 31, 54, 55, 62, 63, 66, 67, 70, 71, 74, 75, 78, 79, 82, 83, 86, 87, 90, 91, 94, 95, 118, 119, 126, 136, 140, 152, 164, 170, 171, 172, 174, 175, 176, 180, 184, 186, 187, 188, 192, 196, 200, 202, 203, 204, 206, 207, 208, 216, 218, 219, 226, 227, 228, 230, 231, 234, 236, 238, 240, 242, 243, 244, 247, 248, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_40 : covered 0xd50d54dc11001000dd0ddcdc1100100000c00000dddddcdc00c00000dd99dc99 layer4 = true := by
  unfold covered
  rw [show gather 0xd50d54dc11001000dd0ddcdc1100100000c00000dddddcdc00c00000dd99dc99 layer4 = 0xddffddffff3fffffffffffffff2bffbbd5ff54fcfffffdfffdfffcfcfffffdff by decide +kernel]
  rw [show keys 0xd50d54dc11001000dd0ddcdc1100100000c00000dddddcdc00c00000dd99dc99 = [0, 3, 4, 7, 10, 11, 12, 14, 15, 16, 19, 20, 23, 24, 26, 27, 28, 30, 31, 54, 55, 66, 67, 68, 70, 71, 74, 75, 76, 78, 79, 80, 82, 83, 84, 86, 87, 88, 90, 91, 92, 94, 95, 118, 119, 140, 152, 156, 162, 163, 164, 166, 167, 170, 171, 172, 174, 175, 176, 178, 179, 184, 186, 187, 188, 190, 191, 204, 216, 220, 226, 227, 228, 230, 231, 234, 236, 238, 240, 242, 243, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_41 : covered 0xdd3bdcbbff03fc333f00fc000b00b800000000000000000044dd44dcddbbdcbd layer4 = true := by
  unfold covered
  rw [show gather 0xdd3bdcbbff03fc333f00fc000b00b800000000000000000044dd44dcddbbdcbd layer4 = 0xffffffffffffffffff3fffffff2bffbbc4dd44dcddffdcfcddffddffffffffff by decide +kernel]
  rw [show keys 0xdd3bdcbbff03fc333f00fc000b00b800000000000000000044dd44dcddbbdcbd = [0, 2, 3, 4, 5, 7, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 34, 35, 36, 38, 39, 42, 46, 48, 50, 51, 52, 54, 55, 58, 62, 139, 140, 141, 143, 152, 153, 155, 170, 171, 172, 173, 174, 175, 184, 185, 186, 187, 188, 189, 192, 193, 196, 197, 202, 203, 204, 205, 206, 207, 208, 209, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 227, 228, 229, 231, 234, 235, 236, 238, 239, 240, 241, 243, 244, 245, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_42 : covered 0xb5bf54fcbfafffaf2b0bac0c0b0a0f0a000000000000000005af10bcafafb0ad layer4 = true := by
  unfold covered
  rw [show gather 0xb5bf54fcbfafffaf2b0bac0c0b0a0f0a000000000000000005af10bcafafb0ad layer4 = 0xffffffffffffffffbfbfffffbfafffafd5ff50fcfffff0fcfffff5ffffffffff by decide +kernel]
  rw [show keys 0xb5bf54fcbfafffaf2b0bac0c0b0a0f0a000000000000000005af10bcafafb0ad = [0, 2, 3, 5, 7, 12, 13, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 29, 31, 34, 35, 36, 37, 39, 44, 48, 49, 50, 51, 53, 55, 56, 58, 129, 131, 136, 137, 138, 139, 145, 147, 152, 153, 155, 162, 163, 170, 171, 173, 175, 176, 177, 179, 184, 185, 187, 189, 192, 193, 194, 195, 197, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 213, 215, 216, 217, 218, 219, 220, 221, 223, 226, 227, 228, 229, 230, 231, 234, 236, 238, 240, 241, 242, 243, 244, 245, 247, 248, 250, 252, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_43 : covered 0xa52f5505af2a5505af2f5505af2a550500a55004a5af540500a55004a5aa5405 layer4 = true := by
  unfold covered
  rw [show gather 0xa52f5505af2a5505af2f5505af2a550500a55004a5af540500a55004a5aa5405 layer4 = 0xffbff5ffffbfffffffbfffffffafffffffff55f5fffff5fdffff55f5ffaff5fd by decide +kernel]
  rw [show keys 0xa52f5505af2a5505af2f5505af2a550500a55004a5af540500a55004a5aa5405 = [0, 2, 10, 12, 14, 17, 19, 21, 23, 24, 26, 29, 31, 34, 44, 46, 48, 50, 53, 55, 64, 66, 74, 76, 78, 80, 81, 82, 83, 85, 87, 88, 90, 93, 95, 98, 108, 110, 112, 114, 117, 119, 128, 130, 136, 138, 140, 142, 145, 147, 149, 152, 153, 154, 155, 157, 159, 160, 162, 168, 170, 172, 174, 176, 177, 178, 179, 181, 184, 185, 186, 187, 189, 191, 192, 194, 200, 202, 204, 206, 209, 211, 213, 216, 217, 218, 219, 221, 223, 224, 226, 232, 234, 236, 238, 240, 241, 242, 243, 245, 248, 250, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_44 : covered 0xb52b4404af0b5505bd2b5505af0a550110854004b5af501510a55014b5aa5405 layer4 = true := by
  unfold covered
  rw [show gather 0xb52b4404af0b5505bd2b5505af0a550110854004b5af501510a55014b5aa5405 layer4 = 0xffbff5ffffbfffffffbfffffffafffffffff55f5fffff5fdffffd5fdffbff5fd by decide +kernel]
  rw [show keys 0xb52b4404af0b5505bd2b5505af0a550110854004b5af501510a55014b5aa5405 = [0, 2, 10, 12, 14, 17, 19, 21, 23, 24, 26, 28, 29, 31, 34, 36, 44, 46, 48, 50, 53, 55, 60, 64, 66, 68, 76, 78, 80, 81, 82, 83, 85, 87, 88, 90, 92, 93, 95, 98, 110, 112, 114, 119, 124, 128, 136, 138, 140, 142, 145, 147, 152, 153, 154, 155, 157, 159, 160, 162, 168, 170, 172, 174, 176, 177, 179, 181, 184, 186, 187, 188, 189, 191, 192, 194, 200, 202, 204, 206, 208, 209, 211, 216, 217, 218, 219, 221, 223, 226, 234, 238, 240, 241, 243, 245, 248, 250, 252, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_45 : covered 0xd4bd40d53f3f50f5000055d50000550000f000d0f0f000f000fd00d4a8aa00ff layer4 = true := by
  unfold covered
  rw [show gather 0xd4bd40d53f3f50f5000055d50000550000f000d0f0f000f000fd00d4a8aa00ff layer4 = 0xfffff5ffffffffffffffffffbf2afffff4ff40fdfffffdfffffffcfffffffdff by decide +kernel]
  rw [show keys 0xd4bd40d53f3f50f5000055d50000550000f000d0f0f000f000fd00d4a8aa00ff = [0, 1, 2, 3, 4, 5, 6, 7, 17, 19, 21, 23, 27, 29, 31, 34, 36, 38, 39, 48, 50, 51, 52, 53, 54, 55, 68, 69, 70, 71, 84, 85, 86, 87, 92, 93, 94, 95, 100, 102, 103, 116, 117, 118, 119, 136, 138, 140, 142, 160, 162, 164, 166, 167, 168, 170, 172, 174, 192, 194, 196, 197, 198, 199, 204, 206, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 224, 226, 228, 230, 231, 238, 240, 242, 243, 244, 245, 247, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check3_46 : covered 0xd5ff55ff3f00ff003f00ff0000000000000000000055005400ff00fc00ff00ff layer4 = true := by
  unfold covered
  rw [show gather 0xd5ff55ff3f00ff003f00ff0000000000000000000055005400ff00fc00ff00ff layer4 = 0xffffffffffffffffffffffff3f2affaa00ff00fcfffffcff55ff55ffffffffff by decide +kernel]
  rw [show keys 0xd5ff55ff3f00ff003f00ff0000000000000000000055005400ff00fc00ff00ff = [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 34, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 66, 68, 70, 80, 82, 84, 86, 168, 169, 170, 171, 172, 173, 174, 175, 184, 185, 186, 187, 188, 189, 200, 201, 202, 203, 204, 205, 206, 207, 216, 217, 218, 219, 220, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

theorem cover3 : (layers 3).all (fun a => covered a (layers 4)) = true := by
  change (layer3.all (fun a => covered a layer4)) = true
  simp only [layer3, List.all_cons, List.all_nil, check3_0, check3_1, check3_2, check3_3, check3_4, check3_5, check3_6, check3_7, check3_8, check3_9, check3_10, check3_11, check3_12, check3_13, check3_14, check3_15, check3_16, check3_17, check3_18, check3_19, check3_20, check3_21, check3_22, check3_23, check3_24, check3_25, check3_26, check3_27, check3_28, check3_29, check3_30, check3_31, check3_32, check3_33, check3_34, check3_35, check3_36, check3_37, check3_38, check3_39, check3_40, check3_41, check3_42, check3_43, check3_44, check3_45, check3_46, Bool.true_and]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_0 : covered 0xf4fdc0d5bfbff5f5bdbdd5d53f2af5aff4fd40d4fdfdf5f5fdfdd4d4fdaff5ff layer5 = true := by
  unfold covered
  rw [show gather 0xf4fdc0d5bfbff5f5bdbdd5d53f2af5aff4fd40d4fdfdf5f5fdfdd4d4fdaff5ff layer5 = 0xfffff5ffffffffffffffffffffbffffffdfff4fdfffffffffffffdfdffffffff by decide +kernel]
  rw [show keys 0xf4fdc0d5bfbff5f5bdbdd5d53f2af5aff4fd40d4fdfdf5f5fdfdd4d4fdaff5ff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 27, 28, 29, 30, 31, 34, 36, 38, 39, 42, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 98, 100, 102, 103, 110, 112, 114, 115, 116, 117, 118, 119, 122, 124, 125, 126, 127, 128, 129, 130, 131, 133, 135, 136, 138, 140, 141, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 162, 164, 166, 167, 168, 170, 172, 174, 175, 176, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 191, 192, 194, 196, 197, 198, 199, 200, 202, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 215, 216, 217, 218, 219, 220, 221, 223, 224, 226, 228, 230, 231, 238, 239, 240, 242, 243, 244, 245, 246, 247, 250, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_1 : covered 0xdddd55dd3f3ffffffdffddff3f2affaa55dd44dcffffdcfdddffc4dcffffddfd layer5 = true := by
  unfold covered
  rw [show gather 0xdddd55dd3f3ffffffdffddff3f2affaa55dd44dcffffdcfdddffc4dcffffddfd layer5 = 0xffffffffffffffffffffffffffbfffffffffddfdfffffffffffffdffffffffff by decide +kernel]
  rw [show keys 0xdddd55dd3f3ffffffdffddff3f2affaa55dd44dcffffdcfdddffc4dcffffddfd = [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 38, 39, 42, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 102, 103, 106, 110, 112, 114, 115, 116, 118, 119, 120, 122, 124, 126, 129, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 170, 171, 172, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 224, 226, 227, 228, 230, 231, 232, 234, 236, 238, 240, 242, 243, 244, 246, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_2 : covered 0xd5bf54ffff3f55ffff3f55ffbf2a55ff40ff00fdffff54fdffff54fdffaa54ff layer5 = true := by
  unfold covered
  rw [show gather 0xd5bf54ffff3f55ffff3f55ffbf2a55ff40ff00fdffff54fdffff54fdffaa54ff layer5 = 0xffffffffffffffffffffffffffbffffffffffcfffffffdfffffffdfffffffdff by decide +kernel]
  rw [show keys 0xd5bf54ffff3f55ffff3f55ffbf2a55ff40ff00fdffff54fdffff54fdffaa54ff = [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 112, 113, 114, 115, 116, 117, 118, 119, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 140, 142, 145, 147, 149, 152, 153, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 170, 172, 174, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 202, 204, 206, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 234, 236, 238, 240, 241, 242, 243, 244, 245, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_3 : covered 0xd5f555f5b5b5f5f5bfbfffff3f2affbf55f554f4f5f5f4f4fffffdfdffabfdfd layer5 = true := by
  unfold covered
  rw [show gather 0xd5f555f5b5b5f5f5bfbfffff3f2affbf55f554f4f5f5f4f4fffffdfdffabfdfd layer5 = 0xffffffffffffffffffffffffffbffffffffffdfdfffffdfdffffffffffffffff by decide +kernel]
  rw [show keys 0xd5f555f5b5b5f5f5bfbfffff3f2affbf55f554f4f5f5f4f4fffffdfdffabfdfd = [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 68, 69, 70, 71, 74, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 98, 100, 101, 102, 103, 106, 108, 110, 112, 114, 116, 117, 118, 119, 120, 122, 124, 126, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 189, 191, 192, 194, 196, 197, 198, 199, 200, 202, 204, 205, 206, 207, 208, 210, 212, 213, 215, 216, 218, 220, 221, 223, 224, 226, 228, 229, 230, 231, 232, 234, 236, 238, 240, 242, 244, 245, 246, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_4 : covered 0xd5ff44cc3f3fffffffffffff3f2bffab44cc0000fffffcfcfffffcfcffbfffbf layer5 = true := by
  unfold covered
  rw [show gather 0xd5ff44cc3f3fffffffffffff3f2bffab44cc0000fffffcfcfffffcfcffbfffbf layer5 = 0xffffffffffffffffffffffffffbffffffffffcfcffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xd5ff44cc3f3fffffffffffff3f2bffab44cc0000fffffcfcfffffcfcffbfffbf = [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 114, 115, 118, 119, 122, 126, 128, 129, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 226, 227, 230, 231, 234, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_5 : covered 0x95bf55ffb5bff5ffbfbf55ffbfaaffbf55ff54fcf5fff4fdffff54fdffabfcfd layer5 = true := by
  unfold covered
  rw [show gather 0x95bf55ffb5bff5ffbfbf55ffbfaaffbf55ff54fcf5fff4fdffff54fdffabfcfd layer5 = 0xffffffffffffffffffffffffffbffffffffffdfffffffdfffffffdffffffffff by decide +kernel]
  rw [show keys 0x95bf55ffb5bff5ffbfbf55ffbfaaffbf55ff54fcf5fff4fdffff54fdffabfcfd = [0, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 151, 152, 153, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 170, 172, 174, 176, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 202, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 215, 216, 218, 220, 221, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 247, 248, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_6 : covered 0xbdbff5f5bfbff5f5bfbff5f5bfabf5a555f55555f5f55555f5f55555f5a55515 layer5 = true := by
  unfold covered
  rw [show gather 0xbdbff5f5bfbff5f5bfbff5f5bfabf5a555f55555f5f55555f5f55555f5a55515 layer5 = 0xffffffffffffffffffffffffffbffffff5ffd5fdfffffdfdfffffdfdfffffdfd by decide +kernel]
  rw [show keys 0xbdbff5f5bfbff5f5bfbff5f5bfabf5a555f55555f5f55555f5f55555f5a55515 = [0, 2, 4, 8, 10, 12, 14, 16, 18, 21, 23, 24, 26, 28, 29, 30, 31, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 53, 54, 55, 56, 58, 60, 61, 62, 63, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 117, 118, 119, 120, 122, 124, 126, 128, 130, 133, 135, 136, 138, 140, 141, 142, 143, 144, 145, 147, 149, 151, 152, 153, 154, 155, 156, 157, 159, 160, 162, 164, 165, 166, 167, 168, 170, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 189, 191, 192, 194, 196, 197, 198, 199, 200, 202, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 215, 216, 217, 218, 219, 220, 221, 223, 224, 226, 228, 229, 230, 231, 232, 234, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 247, 248, 250, 251, 252, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_7 : covered 0xb5bf54fcbfbfffffbfbffcfcbfafffafd5ff50fcfffff0fcfffff0fcffaff0ad layer5 = true := by
  unfold covered
  rw [show gather 0xb5bf54fcbfbfffffbfbffcfcbfafffafd5ff50fcfffff0fcfffff0fcffaff0ad layer5 = 0xfffffdffffffffffffffffffffbffffffffff5ffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xb5bf54fcbfbfffffbfbffcfcbfafffafd5ff50fcfffff0fcfffff0fcffaff0ad = [0, 2, 3, 5, 7, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 127, 128, 129, 130, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149, 151, 152, 153, 154, 155, 156, 157, 159, 162, 163, 164, 165, 166, 167, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 215, 216, 217, 218, 219, 220, 221, 223, 226, 227, 228, 229, 230, 231, 234, 236, 238, 240, 241, 242, 243, 244, 245, 247, 248, 250, 252, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_8 : covered 0xddbf55d5bdbfd5ffbdbfd5ffbd2ad5ff55fd4455fdffd4ddfdffd4ddfdaad5fd layer5 = true := by
  unfold covered
  rw [show gather 0xddbf55d5bdbfd5ffbdbfd5ffbd2ad5ff55fd4455fdffd4ddfdffd4ddfdaad5fd layer5 = 0xffffffffffffffffffffffffffbfffffffffddfdfffffdfffffffdfffffffdff by decide +kernel]
  rw [show keys 0xddbf55d5bdbfd5ffbdbfd5ffbd2ad5ff55fd4455fdffd4ddfdffd4ddfdaad5fd = [0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 17, 19, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 100, 102, 106, 110, 112, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 140, 142, 143, 145, 147, 149, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 170, 172, 174, 175, 176, 177, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 202, 204, 206, 207, 208, 209, 210, 211, 212, 213, 215, 216, 218, 219, 220, 221, 223, 224, 226, 228, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_9 : covered 0xdc3dd4ddfc3ddcddfd3fddddfd2bdd9ddcfdd4dcfcfddcdcfdffdcdcfdabdc9d layer5 = true := by
  unfold covered
  rw [show gather 0xdc3dd4ddfc3ddcddfd3fddddfd2bdd9ddcfdd4dcfcfddcdcfdffdcdcfdabdc9d layer5 = 0xfdffddffffffffffffffffffffbffffffdffddffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xdc3dd4ddfc3ddcddfd3fddddfd2bdd9ddcfdd4dcfcfddcdcfdffdcdcfdabdc9d = [0, 2, 3, 4, 7, 10, 11, 12, 14, 15, 16, 17, 19, 21, 23, 24, 26, 27, 28, 29, 30, 31, 34, 35, 36, 38, 39, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 66, 67, 68, 70, 71, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 98, 99, 100, 102, 103, 106, 108, 110, 111, 112, 114, 115, 116, 117, 118, 119, 122, 123, 124, 126, 127, 128, 130, 131, 132, 135, 136, 138, 139, 140, 142, 143, 144, 145, 147, 149, 152, 154, 155, 156, 157, 158, 159, 160, 162, 163, 164, 166, 167, 168, 170, 171, 172, 174, 175, 176, 177, 178, 179, 180, 181, 184, 186, 187, 188, 189, 190, 191, 192, 194, 195, 196, 198, 199, 202, 203, 204, 206, 207, 208, 210, 211, 212, 213, 218, 219, 220, 221, 222, 223, 224, 226, 227, 228, 230, 231, 234, 236, 238, 239, 240, 242, 243, 244, 245, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_10 : covered 0x95bf54fcbdbfdcfdbfbffdffbfaaffabd5ff54fcddffd4fcfffffcfdffbffcfd layer5 = true := by
  unfold covered
  rw [show gather 0x95bf54fcbdbfdcfdbfbffdffbfaaffabd5ff54fcddffd4fcfffffcfdffbffcfd layer5 = 0xfffffdffffffffffffffffffffbffffffffffdfffffffdffffffffffffffffff by decide +kernel]
  rw [show keys 0x95bf54fcbdbfdcfdbfbffdffbfaaffabd5ff54fcddffd4fcfffffcfdffbffcfd = [0, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 127, 128, 129, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 151, 152, 153, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 189, 191, 192, 194, 195, 196, 197, 198, 199, 202, 203, 204, 206, 207, 208, 209, 210, 211, 212, 213, 215, 216, 218, 219, 220, 221, 223, 226, 227, 228, 229, 230, 231, 234, 236, 238, 240, 241, 242, 243, 244, 245, 247, 248, 250, 252, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_11 : covered 0xdd9d55ddbf3fffffdd9dddddbf2bffbb55dd54dcffffdddddddddcdcffbbdd9d layer5 = true := by
  unfold covered
  rw [show gather 0xdd9d55ddbf3fffffdd9dddddbf2bffbb55dd54dcffffdddddddddcdcffbbdd9d layer5 = 0xffffffffffffffffffffffffffbfffffffffddfdfffffffffffffdfdffffffff by decide +kernel]
  rw [show keys 0xdd9d55ddbf3fffffdd9dddddbf2bffbb55dd54dcffffdddddddddcdcffbbdd9d = [0, 2, 3, 4, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 38, 39, 42, 43, 44, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 62, 63, 64, 66, 67, 68, 70, 71, 72, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 102, 103, 106, 108, 110, 112, 114, 115, 116, 118, 119, 120, 122, 124, 126, 128, 129, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 147, 149, 152, 153, 154, 155, 156, 157, 159, 160, 162, 163, 164, 166, 167, 168, 170, 171, 172, 174, 175, 176, 178, 179, 180, 183, 184, 186, 187, 188, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 223, 224, 226, 227, 228, 230, 231, 232, 234, 236, 238, 240, 242, 243, 244, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_12 : covered 0xbdbf44ccbfbfddddbdbfd5ddbfabffbbdddd4044ffffd0d5fdffd4dcffbbf5bd layer5 = true := by
  unfold covered
  rw [show gather 0xbdbf44ccbfbfddddbdbfd5ddbfabffbbdddd4044ffffd0d5fdffd4dcffbbf5bd layer5 = 0xffffddffffffffffffffffffffbfffffffffd5fdfffffffffffffdffffffffff by decide +kernel]
  rw [show keys 0xbdbf44ccbfbfddddbdbfd5ddbfabffbbdddd4044ffffd0d5fdffd4dcffbbf5bd = [0, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 38, 39, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 66, 68, 70, 71, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 102, 110, 112, 114, 115, 116, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 147, 149, 151, 152, 153, 154, 155, 156, 157, 159, 160, 162, 163, 164, 166, 167, 168, 170, 172, 174, 175, 176, 177, 178, 179, 180, 181, 183, 184, 186, 187, 188, 189, 191, 192, 194, 195, 196, 198, 199, 200, 202, 203, 204, 206, 207, 208, 209, 210, 211, 212, 213, 215, 216, 217, 218, 219, 220, 221, 223, 226, 227, 230, 231, 234, 238, 240, 241, 242, 243, 244, 245, 247, 248, 250, 251, 252, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_13 : covered 0xd5ff55ffffffffff3f3fffff3f2bffab55ff54fcfffffcfcfffffcfcffbffcbd layer5 = true := by
  unfold covered
  rw [show gather 0xd5ff55ffffffffff3f3fffff3f2bffab55ff54fcfffffcfcfffffcfcffbffcbd layer5 = 0xffffffffffffffffffffffffffbffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xd5ff55ffffffffff3f3fffff3f2bffab55ff54fcfffffcfcfffffcfcffbffcbd = [0, 2, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 128, 129, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_14 : covered 0xddff55dd9d3fddddffbfdddd3f2bdd9dddff54dcddffdcdcffffdcddffabdc9d layer5 = true := by
  unfold covered
  rw [show gather 0xddff55dd9d3fddddffbfdddd3f2bdd9dddff54dcddffdcdcffffdcddffabdc9d layer5 = 0xffffddffffffffffffffffffffbfffffffffddfffffffdffffffffffffffffff by decide +kernel]
  rw [show keys 0xddff55dd9d3fddddffbfdddd3f2bdd9dddff54dcddffdcdcffffdcddffabdc9d = [0, 2, 3, 4, 7, 10, 11, 12, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 70, 71, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 98, 99, 100, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 130, 131, 132, 135, 136, 138, 139, 140, 142, 143, 144, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 162, 163, 164, 166, 167, 168, 170, 171, 172, 174, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 194, 195, 196, 198, 199, 200, 202, 203, 204, 206, 207, 208, 209, 210, 211, 212, 213, 216, 218, 219, 220, 223, 224, 226, 227, 228, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_15 : covered 0xdc3fdcfcff3ffcffff3ffcffff3bffbbc0cc40ccccccccccfffffcfcffbbfcbb layer5 = true := by
  unfold covered
  rw [show gather 0xdc3fdcfcff3ffcffff3ffcffff3bffbbc0cc40ccccccccccfffffcfcffbbfcbb layer5 = 0xfffffdffffffffffffffffffffbfffffddffdcffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xdc3fdcfcff3ffcffff3ffcffff3bffbbc0cc40ccccccccccfffffcfcffbbfcbb = [0, 1, 3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 70, 71, 74, 75, 78, 79, 82, 83, 86, 87, 90, 91, 94, 95, 98, 99, 102, 103, 110, 114, 115, 118, 119, 126, 127, 128, 129, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 147, 148, 149, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 222, 223, 226, 227, 228, 229, 230, 231, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_16 : covered 0xddffddddbfbfddddbfbfdddd3f2add99cccc4444ccccccccffffdcdcffbbdddd layer5 = true := by
  unfold covered
  rw [show gather 0xddffddddbfbfddddbfbfdddd3f2add99cccc4444ccccccccffffdcdcffbbdddd layer5 = 0xffffddffffffffffffffffffffbfffffddffddfdffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xddffddddbfbfddddbfbfdddd3f2add99cccc4444ccccccccffffdcdcffbbdddd = [0, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 38, 39, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 70, 71, 74, 75, 78, 79, 82, 83, 86, 87, 90, 91, 94, 95, 98, 102, 106, 110, 114, 115, 118, 119, 122, 123, 126, 127, 128, 131, 132, 135, 136, 138, 139, 140, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 162, 163, 164, 166, 167, 168, 170, 171, 172, 174, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 189, 191, 192, 194, 195, 196, 198, 199, 200, 202, 203, 204, 206, 207, 208, 209, 210, 211, 212, 213, 215, 216, 217, 218, 219, 220, 221, 223, 224, 226, 227, 228, 230, 231, 232, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_17 : covered 0xf53ff5ffff3fffffff3fffffff2fffaf50f550f4f5fff4fd50f550f4f5aff4ad layer5 = true := by
  unfold covered
  rw [show gather 0xf53ff5ffff3fffffff3fffffff2fffaf50f550f4f5fff4fd50f550f4f5aff4ad layer5 = 0xffffffffffffffffffffffffffbffffff5fff5fffffffffffffffdffffffffff by decide +kernel]
  rw [show keys 0xf53ff5ffff3fffffff3fffffff2fffaf50f550f4f5fff4fd50f550f4f5aff4ad = [0, 2, 3, 5, 7, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 28, 29, 30, 31, 34, 36, 37, 38, 39, 44, 46, 48, 50, 52, 53, 54, 55, 60, 62, 64, 66, 67, 68, 69, 70, 71, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 98, 100, 101, 102, 103, 108, 110, 112, 114, 116, 117, 118, 119, 124, 126, 128, 129, 130, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 248, 250, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_18 : covered 0xddffc4ccffffffff3f3fcccc3f2affbbcccc0000fcfdfcfcfdffccccffbbffff layer5 = true := by
  unfold covered
  rw [show gather 0xddffc4ccffffffff3f3fcccc3f2affbbcccc0000fcfdfcfcfdffccccffbbffff layer5 = 0xffffddffffffffffffffffffffbffffffdffdcfcffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xddffc4ccffffffff3f3fcccc3f2affbbcccc0000fcfdfcfcfdffccccffbbffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 38, 39, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 114, 115, 118, 119, 122, 123, 126, 127, 128, 129, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 162, 163, 166, 167, 170, 171, 174, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 226, 227, 230, 231, 234, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_19 : covered 0xffff44ccbf3fddddffbfdddd3f2affbfddff0000ffff54dcffff0054ffabfcfd layer5 = true := by
  unfold covered
  rw [show gather 0xffff44ccbf3fddddffbfdddd3f2affbfddff0000ffff54dcffff0054ffabfcfd layer5 = 0xffffddffffffffffffffffffffbfffffffff55ffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffff44ccbf3fddddffbfdddd3f2affbfddff0000ffff54dcffff0054ffabfcfd = [0, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 38, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 70, 71, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 162, 163, 164, 166, 167, 168, 170, 171, 172, 174, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 194, 195, 196, 198, 199, 200, 202, 203, 204, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 223, 226, 227, 230, 231, 234, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_20 : covered 0xfffff0ff3f3fffffffffffff3f2affaa50f000f0f0f000f0ffff00fcffff00ff layer5 = true := by
  unfold covered
  rw [show gather 0xfffff0ff3f3fffffffffffff3f2affaa50f000f0f0f000f0ffff00fcffff00ff layer5 = 0xffffffffffffffffffffffffffbffffff5ff54ffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xfffff0ff3f3fffffffffffff3f2affaa50f000f0f0f000f0ffff00fcffff00ff = [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 68, 69, 70, 71, 84, 85, 86, 87, 92, 93, 94, 95, 100, 101, 102, 103, 116, 117, 118, 119, 124, 126, 129, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 224, 225, 226, 227, 228, 229, 230, 231, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_21 : covered 0xbfbf5555bfbf5555bfbf5555bfaa5555ffff5555ffff5555ffff5555ffaa5555 layer5 = true := by
  unfold covered
  rw [show gather 0xbfbf5555bfbf5555bfbf5555bfaa5555ffff5555ffff5555ffff5555ffaa5555 layer5 = 0xffff55ffffffffffffffffffffbfffffffff55fdfffffdfdfffffdfdfffffdfd by decide +kernel]
  rw [show keys 0xbfbf5555bfbf5555bfbf5555bfaa5555ffff5555ffff5555ffff5555ffaa5555 = [0, 2, 4, 6, 8, 10, 12, 14, 17, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 36, 38, 40, 42, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 68, 70, 72, 74, 76, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 100, 102, 104, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 130, 132, 134, 136, 138, 140, 142, 145, 147, 149, 151, 152, 153, 154, 155, 156, 157, 159, 160, 162, 164, 166, 168, 170, 172, 174, 176, 177, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 189, 191, 192, 194, 196, 198, 200, 202, 204, 206, 208, 209, 210, 211, 212, 213, 215, 216, 217, 218, 219, 220, 221, 223, 224, 226, 228, 230, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 247, 248, 249, 250, 251, 252, 253, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_22 : covered 0xd5ffd5ffff3fffffff3fffff3f2affaa55fd54fcfdfdfcfcfdfdfcfcfdfdfcfd layer5 = true := by
  unfold covered
  rw [show gather 0xd5ffd5ffff3fffffff3fffff3f2affaa55fd54fcfdfdfcfcfdfdfcfcfdfdfcfd layer5 = 0xffffffffffffffffffffffffffbffffffdfffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xd5ffd5ffff3fffffff3fffff3f2affaa55fd54fcfdfdfcfcfdfdfcfcfdfdfcfd = [0, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 129, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_23 : covered 0xd5ffd0fffffff0ff3f3fffff3f2affaf50ff00fcf0ff00fcfcfffcfffcaffcff layer5 = true := by
  unfold covered
  rw [show gather 0xd5ffd0fffffff0ff3f3fffff3f2affaf50ff00fcf0ff00fcfcfffcfffcaffcff layer5 = 0xffffffffffffffffffffffffffbffffffdfffcfffffffcffffffffffffffffff by decide +kernel]
  rw [show keys 0xd5ffd0fffffff0ff3f3fffff3f2affaf50ff00fcf0ff00fcfcfffcfffcaffcff = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 80, 81, 82, 83, 84, 85, 86, 87, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 112, 113, 114, 115, 116, 117, 118, 119, 124, 126, 128, 129, 130, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 192, 193, 194, 195, 196, 197, 198, 199, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_24 : covered 0xd5ff55ff3f3fffffffffffff3f2affaa00ff00fcfffffcff00ff00fcfffffcff layer5 = true := by
  unfold covered
  rw [show gather 0xd5ff55ff3f3fffffffffffff3f2affaa00ff00fcfffffcff00ff00fcfffffcff layer5 = 0xffffffffffffffffffffffffffbffffffffffcfffffffffffffffcffffffffff by decide +kernel]
  rw [show keys 0xd5ff55ff3f3fffffffffffff3f2affaa00ff00fcfffffcff00ff00fcfffffcff = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 54, 55, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 112, 113, 114, 115, 116, 117, 118, 119, 129, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_25 : covered 0xdd3fdcffff3ffcffff3ffcffff2bfcbbc4dd44dcddffdcfcccddccdcddbbdcbd layer5 = true := by
  unfold covered
  rw [show gather 0xdd3fdcffff3ffcffff3ffcffff2bfcbbc4dd44dcddffdcfcccddccdcddbbdcbd layer5 = 0xfffffdffffffffffffffffffffbfffffddffddffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xdd3fdcffff3ffcffff3ffcffff2bfcbbc4dd44dcddffdcfcccddccdcddbbdcbd = [0, 2, 3, 4, 5, 7, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 30, 31, 34, 35, 36, 38, 39, 42, 43, 46, 47, 48, 50, 51, 52, 54, 55, 58, 59, 62, 63, 66, 67, 68, 69, 70, 71, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 98, 99, 100, 102, 103, 106, 110, 112, 114, 115, 116, 118, 119, 122, 126, 127, 128, 129, 131, 132, 133, 135, 138, 139, 140, 141, 142, 143, 144, 145, 147, 149, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check4_26 : covered 0xffffffffffffffff3f3fffff3f2affaa000000000055005455ff55ffffffffff layer5 = true := by
  unfold covered
  rw [show gather 0xffffffffffffffff3f3fffff3f2affaa000000000055005455ff55ffffffffff layer5 = 0xffffffffffffffffffffffffffbfffff55ff54fcfffffcfdffffffffffffffff by decide +kernel]
  rw [show keys 0xffffffffffffffff3f3fffff3f2affaa000000000055005455ff55ffffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 60, 62, 66, 68, 70, 80, 82, 84, 86, 129, 131, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147, 149, 152, 153, 154, 155, 156, 157, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

theorem cover4 : (layers 4).all (fun a => covered a (layers 5)) = true := by
  change (layer4.all (fun a => covered a layer5)) = true
  simp only [layer4, List.all_cons, List.all_nil, check4_0, check4_1, check4_2, check4_3, check4_4, check4_5, check4_6, check4_7, check4_8, check4_9, check4_10, check4_11, check4_12, check4_13, check4_14, check4_15, check4_16, check4_17, check4_18, check4_19, check4_20, check4_21, check4_22, check4_23, check4_24, check4_25, check4_26, Bool.true_and]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_0 : covered 0xffffd5ffffffffffffffffffffbffffffdff54fffffffcfffffffcfffffffcff layer6 = true := by
  unfold covered
  rw [show gather 0xffffd5ffffffffffffffffffffbffffffdff54fffffffcfffffffcfffffffcff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffffd5ffffffffffffffffffffbffffffdff54fffffffcfffffffcfffffffcff = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_1 : covered 0xf5fff5ffffffffffffffffffffbffffff5fff4fcfffffdfffffffcfdffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xf5fff5ffffffffffffffffffffbffffff5fff4fcfffffdfffffffcfdffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xf5fff5ffffffffffffffffffffbffffff5fff4fcfffffdfffffffcfdffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_2 : covered 0xfffff5ffffffffffffffffffffbffffff5ff54fcfffffcfdfffffdffffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xfffff5ffffffffffffffffffffbffffff5ff54fcfffffcfdfffffdffffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xfffff5ffffffffffffffffffffbffffff5ff54fcfffffcfdfffffdffffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_3 : covered 0xffffddffffffffffffffffffffbfffffddff54fcfffffcfcffffffffffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xffffddffffffffffffffffffffbfffffddff54fcfffffcfcffffffffffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffffddffffffffffffffffffffbfffffddff54fcfffffcfcffffffffffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_4 : covered 0xfdfff5ffffffffffffffffffffbffffff5ffd5fdfffffdfdfffffdfdfffffdfd layer6 = true := by
  unfold covered
  rw [show gather 0xfdfff5ffffffffffffffffffffbffffff5ffd5fdfffffdfdfffffdfdfffffdfd layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xfdfff5ffffffffffffffffffffbffffff5ffd5fdfffffdfdfffffdfdfffffdfd = [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_5 : covered 0xddffddffffffffffffffffffffbfffffddffdcfdfffffdfffffffcfdfffffdff layer6 = true := by
  unfold covered
  rw [show gather 0xddffddffffffffffffffffffffbfffffddffdcfdfffffdfffffffcfdfffffdff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xddffddffffffffffffffffffffbfffffddffdcfdfffffdfffffffcfdfffffdff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_6 : covered 0xffff55ffffffffffffffffffffbfffffffff54fcfffffcfcffffffffffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xffff55ffffffffffffffffffffbfffffffff54fcfffffcfcffffffffffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffff55ffffffffffffffffffffbfffffffff54fcfffffcfcffffffffffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_7 : covered 0xffff55ffffffffffffffffffffbfffffffff54fdfffffcfffffffcfffffffdff layer6 = true := by
  unfold covered
  rw [show gather 0xffff55ffffffffffffffffffffbfffffffff54fdfffffcfffffffcfffffffdff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffff55ffffffffffffffffffffbfffffffff54fdfffffcfffffffcfffffffdff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_8 : covered 0xffffffffffffffffffffffffffbfffff55ff54fdfffffdfffffffcfdfffffdff layer6 = true := by
  unfold covered
  rw [show gather 0xffffffffffffffffffffffffffbfffff55ff54fdfffffdfffffffcfdfffffdff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffffffffffffffffffffffffffbfffff55ff54fdfffffdfffffffcfdfffffdff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_9 : covered 0xf5fff5ffffffffffffffffffffbffffff5fff4fcfffffffffffffcfcffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xf5fff5ffffffffffffffffffffbffffff5fff4fcfffffffffffffcfcffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xf5fff5ffffffffffffffffffffbffffff5fff4fcfffffffffffffcfcffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_10 : covered 0xffffddffffffffffffffffffffbfffffddff54fcfffffcfdfffffdffffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xffffddffffffffffffffffffffbfffffddff54fcfffffcfdfffffdffffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffffddffffffffffffffffffffbfffffddff54fcfffffcfdfffffdffffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_11 : covered 0xffff55ffffffffffffffffffffbfffffffff55fdfffffdfdfffffdfdfffffdfd layer6 = true := by
  unfold covered
  rw [show gather 0xffff55ffffffffffffffffffffbfffffffff55fdfffffdfdfffffdfdfffffdfd layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffff55ffffffffffffffffffffbfffffffff55fdfffffdfdfffffdfdfffffdfd = [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_12 : covered 0xffff55ffffffffffffffffffffbfffffffff54fcfffffffffffffcfcffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xffff55ffffffffffffffffffffbfffffffff54fcfffffffffffffcfcffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffff55ffffffffffffffffffffbfffffffff54fcfffffffffffffcfcffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_13 : covered 0xfdffddffffffffffffffffffffbfffffddffd4fcfffffdfffffffcfdffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xfdffddffffffffffffffffffffbfffffddffd4fcfffffdfffffffcfdffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xfdffddffffffffffffffffffffbfffffddffd4fcfffffdfffffffcfdffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_14 : covered 0xffffffffffffffffffffffffffbfffff55ff55fdfffffdfdfffffdfdfffffdfd layer6 = true := by
  unfold covered
  rw [show gather 0xffffffffffffffffffffffffffbfffff55ff55fdfffffdfdfffffdfdfffffdfd layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffffffffffffffffffffffffffbfffff55ff55fdfffffdfdfffffdfdfffffdfd = [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_15 : covered 0xfdfffdffffffffffffffffffffbfffffd5ffd4fdfffffdfdfffffdfdfffffdff layer6 = true := by
  unfold covered
  rw [show gather 0xfdfffdffffffffffffffffffffbfffffd5ffd4fdfffffdfdfffffdfdfffffdff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xfdfffdffffffffffffffffffffbfffffd5ffd4fdfffffdfdfffffdfdfffffdff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_16 : covered 0xf5fff5ffffffffffffffffffffbffffff5fff4fdfffffcfdfffffdfffffffdff layer6 = true := by
  unfold covered
  rw [show gather 0xf5fff5ffffffffffffffffffffbffffff5fff4fdfffffcfdfffffdfffffffdff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xf5fff5ffffffffffffffffffffbffffff5fff4fdfffffcfdfffffdfffffffdff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_17 : covered 0xddffddffffffffffffffffffffbfffffddffdcfcfffffdfdfffffdfdffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xddffddffffffffffffffffffffbfffffddffdcfcfffffdfdfffffdfdffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xddffddffffffffffffffffffffbfffffddffdcfcfffffdfdfffffdfdffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_18 : covered 0xffffffffffffffffffffffffffbfffff55ff54fcfffffcfcffffffffffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xffffffffffffffffffffffffffbfffff55ff54fcfffffcfcffffffffffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffffffffffffffffffffffffffbfffff55ff54fcfffffcfcffffffffffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_19 : covered 0xddffddffffffffffffffffffffbfffffddffdcfffffffcfffffffcfffffffcff layer6 = true := by
  unfold covered
  rw [show gather 0xddffddffffffffffffffffffffbfffffddffdcfffffffcfffffffcfffffffcff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xddffddffffffffffffffffffffbfffffddffdcfffffffcfffffffcfffffffcff = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_20 : covered 0xfdffd5ffffffffffffffffffffbffffffdffd4fcfffffcfcffffffffffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xfdffd5ffffffffffffffffffffbffffffdffd4fcfffffcfcffffffffffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xfdffd5ffffffffffffffffffffbffffffdffd4fcfffffcfcffffffffffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_21 : covered 0xfdffddffffffffffffffffffffbfffffddffd4fcfffffffffffffcfcffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xfdffddffffffffffffffffffffbfffffddffd4fcfffffffffffffcfcffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xfdffddffffffffffffffffffffbfffffddffd4fcfffffffffffffcfcffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_22 : covered 0xfdffd5ffffffffffffffffffffbffffffdffd5fdfffffdfdfffffdfdfffffdfd layer6 = true := by
  unfold covered
  rw [show gather 0xfdffd5ffffffffffffffffffffbffffffdffd5fdfffffdfdfffffdfdfffffdfd layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xfdffd5ffffffffffffffffffffbffffffdffd5fdfffffdfdfffffdfdfffffdfd = [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_23 : covered 0xddffddffffffffffffffffffffbfffffddffddfdfffffdfdfffffdfdfffffdfd layer6 = true := by
  unfold covered
  rw [show gather 0xddffddffffffffffffffffffffbfffffddffddfdfffffdfdfffffdfdfffffdfd layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xddffddffffffffffffffffffffbfffffddffddfdfffffdfdfffffdfdfffffdfd = [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_24 : covered 0xf5fff5ffffffffffffffffffffbffffff5fff4fdfffffdfdfffffdfdfffffdff layer6 = true := by
  unfold covered
  rw [show gather 0xf5fff5ffffffffffffffffffffbffffff5fff4fdfffffdfdfffffdfdfffffdff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xf5fff5ffffffffffffffffffffbffffff5fff4fdfffffdfdfffffdfdfffffdff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_25 : covered 0xfdffd5ffffffffffffffffffffbffffffdffd4fdfffffdfdfffffdfdfffffdff layer6 = true := by
  unfold covered
  rw [show gather 0xfdffd5ffffffffffffffffffffbffffffdffd4fdfffffdfdfffffdfdfffffdff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xfdffd5ffffffffffffffffffffbffffffdffd4fdfffffdfdfffffdfdfffffdff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 106, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_26 : covered 0xf5fff5ffffffffffffffffffffbffffff5fff4fffffffcfffffffcfffffffcff layer6 = true := by
  unfold covered
  rw [show gather 0xf5fff5ffffffffffffffffffffbffffff5fff4fffffffcfffffffcfffffffcff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xf5fff5ffffffffffffffffffffbffffff5fff4fffffffcfffffffcfffffffcff = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 250, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_27 : covered 0xffffd5ffffffffffffffffffffbffffffdff54fcfffffdfffffffcfdffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xffffd5ffffffffffffffffffffbffffffdff54fcfffffdfffffffcfdffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffffd5ffffffffffffffffffffbffffffdff54fcfffffdfffffffcfdffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 236, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_28 : covered 0xffffffffffffffffffffffffffbfffff55ff54fcfffffffffffffcfcffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xffffffffffffffffffffffffffbfffff55ff54fcfffffffffffffcfcffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffffffffffffffffffffffffffbfffff55ff54fcfffffffffffffcfcffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_29 : covered 0xfffffdffffffffffffffffffffbfffffd5ff54fffffffcfffffffcfffffffcff layer6 = true := by
  unfold covered
  rw [show gather 0xfffffdffffffffffffffffffffbfffffd5ff54fffffffcfffffffcfffffffcff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xfffffdffffffffffffffffffffbfffffd5ff54fffffffcfffffffcfffffffcff = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem check5_30 : covered 0xffffffffffffffffffffffffffbfffff55ff54fcfffffcfdfffffdffffffffff layer6 = true := by
  unfold covered
  rw [show gather 0xffffffffffffffffffffffffffbfffff55ff54fcfffffcfdfffffdffffffffff layer6 = 0xfffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffff by decide +kernel]
  rw [show keys 0xffffffffffffffffffffffffffbfffff55ff54fcfffffcfdfffffdffffffffff = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 106, 108, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 124, 126, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255] by decide +kernel]
  decide +kernel

theorem cover5 : (layers 5).all (fun a => covered a (layers 6)) = true := by
  change (layer5.all (fun a => covered a layer6)) = true
  simp only [layer5, List.all_cons, List.all_nil, check5_0, check5_1, check5_2, check5_3, check5_4, check5_5, check5_6, check5_7, check5_8, check5_9, check5_10, check5_11, check5_12, check5_13, check5_14, check5_15, check5_16, check5_17, check5_18, check5_19, check5_20, check5_21, check5_22, check5_23, check5_24, check5_25, check5_26, check5_27, check5_28, check5_29, check5_30, Bool.true_and]


theorem coverAll (k : Fin 6) :
    (layers k.val).all (fun a => covered a (layers (k.val+1))) = true := by
  fin_cases k
  · exact cover0
  · exact cover1
  · exact cover2
  · exact cover3
  · exact cover4
  · exact cover5

theorem lastLayer : (layers 6).all (fun a => !a.testBit goal) = true := by decide +kernel

def initial : List Nat := 0::255::sampleBase

theorem initial_bound : ∀ u ∈ initial, u < 256 := by
  intro u hu
  simp [initial,sampleBase] at hu
  rcases hu with h|h|h|h|h|h <;> subst u <;> decide

theorem startLayer : ∃ a ∈ layers 0, ∀ u ∈ initial, u ∈ keys a := by
  refine ⟨_, List.mem_cons_self, ?_⟩
  intro u hu
  simp [initial,sampleBase] at hu
  rcases hu with h|h|h|h|h|h <;> subst u <;> decide +kernel

theorem no_route (n k a : Nat) (hk : k+n = 6) (ha : a ∈ layers k)
    (h : Route (keys a) n) : False := by
  induction n generalizing k a with
  | zero =>
    have he : k = 6 := by omega
    subst k
    have hn := List.all_eq_true.mp lastLayer a ha
    cases h with
    | done hf => simp [(keys_spec.mp hf).2] at hn
  | succ n ih =>
    have hlen : k < 6 := by omega
    cases h with
    | go hz hroute =>
      have hcover := List.all_eq_true.mp (coverAll ⟨k,hlen⟩) a ha
      obtain ⟨b,hb,hab⟩ := cover_step hcover hz
      exact ih (k+1) b (by omega) hb (hroute.liftAll _ hab)

theorem lower : ∀ s, HasCircuitSize 4 antitone4 s → 7 ≤ s := by
  rintro s ⟨c,hf,hsize,he⟩
  by_contra! hs
  have hg : ∀ g ∈ c.gates, goodGate g := fun g h =>
    by simpa [goodGate,allowedOp] using hf g h
  have route := bwRun_route sampleBase initial c.gates c.output
    (by simp [initial]) (by simp [initial]) initial_bound
    (fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)) hg (bw_output_goal c hf he)
  have rt := route.pad (by simp [initial]) (6-c.gates.length)
  change c.gates.length ≤ s at hsize
  have hsz : c.gates.length + (6-c.gates.length) = 6 := by omega
  rw [hsz] at rt
  obtain ⟨a,ha,hA⟩ := startLayer
  exact no_route 6 0 a (by decide) ha (rt.liftAll _ hA)

end PrivateBase4.B383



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

def tab0 (x : Fin 7 → Bool) : Bool := (1506379599679169453884281192447 : ℕ).testBit (tableIndex x)
def tab1 (x : Fin 6 → Bool) : Bool := (1442559255642111 : ℕ).testBit (tableIndex x)
def tab2 (x : Fin 5 → Bool) : Bool := (25165823 : ℕ).testBit (tableIndex x)
def tab3 (x : Fin 4 → Bool) : Bool := (383 : ℕ).testBit (tableIndex x)
theorem lb3 : ∀ s, HasCircuitSize 4 tab3 s → 7 ≤ s := PrivateBase4.B383.lower

theorem eq2_1 : (fun x : Fin 4 → Bool => tab2 (insertBit ⟨4, by decide⟩ true x)) = tab3 := by
  have h : ∀ x : Fin 4 → Bool, tab2 (insertBit ⟨4, by decide⟩ true x) = tab3 x := by
    decide +kernel
  exact funext h
theorem lb2 : ∀ s, HasCircuitSize 5 tab2 s → 8 ≤ s := by
  refine size_ge_add_one_of_restrict tab2 ⟨4, by decide⟩ true
    ⟨bitsAt 7, by decide +kernel⟩
    ⟨bitsAt 7, bitsAt 0, by decide +kernel⟩
    7 ?_
  · rw [eq2_1]; intro s hs; have h := lb3 s hs; omega

theorem eq1_0 : (fun x : Fin 5 → Bool => tab1 (insertBit ⟨1, by decide⟩ false x)) = tab2 := by
  have h : ∀ x : Fin 5 → Bool, tab1 (insertBit ⟨1, by decide⟩ false x) = tab2 x := by
    decide +kernel
  exact funext h
theorem lb1 : ∀ s, HasCircuitSize 6 tab1 s → 9 ≤ s := by
  refine size_ge_add_one_of_restrict tab1 ⟨1, by decide⟩ false
    ⟨bitsAt 22, by decide +kernel⟩
    ⟨bitsAt 23, bitsAt 0, by decide +kernel⟩
    8 ?_
  · rw [eq1_0]; intro s hs; have h := lb2 s hs; omega

theorem eq0_0 : (fun x : Fin 6 → Bool => tab0 (insertBit ⟨0, by decide⟩ false x)) = tab1 := by
  have h : ∀ x : Fin 6 → Bool, tab0 (insertBit ⟨0, by decide⟩ false x) = tab1 x := by
    decide +kernel
  exact funext h
def tab4 (x : Fin 6 → Bool) : Bool := (303465209266175 : ℕ).testBit (tableIndex x)
theorem eq4_0 : (fun x : Fin 5 → Bool => tab4 (insertBit ⟨1, by decide⟩ false x)) = tab2 := by
  have h : ∀ x : Fin 5 → Bool, tab4 (insertBit ⟨1, by decide⟩ false x) = tab2 x := by
    decide +kernel
  exact funext h
theorem lb4 : ∀ s, HasCircuitSize 6 tab4 s → 9 ≤ s := by
  refine size_ge_add_one_of_restrict tab4 ⟨1, by decide⟩ false
    ⟨bitsAt 20, by decide +kernel⟩
    ⟨bitsAt 23, bitsAt 0, by decide +kernel⟩
    8 ?_
  · rw [eq4_0]; intro s hs; have h := lb2 s hs; omega

theorem eq0_1 : (fun x : Fin 6 → Bool => tab0 (insertBit ⟨0, by decide⟩ true x)) = tab4 := by
  have h : ∀ x : Fin 6 → Bool, tab0 (insertBit ⟨0, by decide⟩ true x) = tab4 x := by
    decide +kernel
  exact funext h
theorem lb0 : ∀ s, HasCircuitSize 7 tab0 s → 11 ≤ s := by
  refine size_ge_add_two_of_restrict tab0 ⟨0, by decide⟩
    ⟨bitsAt 42, by decide +kernel⟩
    ⟨bitsAt 45, bitsAt 0, by decide +kernel⟩
    ⟨bitsAt 42, bitsAt 0, by decide +kernel⟩
    9 ?_ ?_
  · rw [eq0_0]; intro s hs; have h := lb1 s hs; omega
  · rw [eq0_1]; intro s hs; have h := lb4 s hs; omega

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

def actual (x : Fin 7 → Bool) : Bool := (340282365414558863784205153547487019008 : ℕ).testBit (tableIndex x)

theorem actual_lower (s : ℕ) (h : HasCircuitSize 7 actual s) : 10 ≤ s := by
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

def witness : Circuit := ⟨[⟨.and, [0,2]⟩,
  ⟨.or, [3,7]⟩,
  ⟨.or, [1,2]⟩,
  ⟨.and, [8,9]⟩,
  ⟨.or, [5,10]⟩,
  ⟨.or, [1,8]⟩,
  ⟨.and, [5,12]⟩,
  ⟨.or, [4,13]⟩,
  ⟨.and, [11,14]⟩,
  ⟨.and, [6,15]⟩],16⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 actual 10 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo,witness]
  · decide +kernel

end PrivateRestrictionProof


end PEqualNP.Outside.V_meta_108237__k10

theorem PEqualNP.Outside.V_meta_108237__k10 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365414558863784205153547487019008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365414558863784205153547487019008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 10 ≤ s :=
  ⟨PEqualNP.Outside.V_meta_108237__k10.PrivateRestrictionProof.upper, PEqualNP.Outside.V_meta_108237__k10.PrivateRestrictionProof.actual_lower⟩

