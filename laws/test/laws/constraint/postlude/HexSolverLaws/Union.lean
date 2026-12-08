module

public import Lynx
public import HexSolverLaws.AnyAll

@[expose] public section

open Lynx

/-!
A model of `HexSolver.Constraint.union/2` on a range and the inputs it merges
itself: two ranges that overlap or touch, and a range with a version it allows
or that is exactly one of its bounds.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-- The maximum of `l` meets the minimum of `r`, and one of them includes it. -/
def touchHi (l r : RM) : Bool :=
  match l.hi, r.lo with
  | some h, some m => vc h m == .eq && (l.ih || r.il)
  | _, _ => false

/-- The minimum of `l` meets the maximum of `r`, and one of them includes it. -/
def touchLo (l r : RM) : Bool :=
  match l.lo, r.hi with
  | some m, some h => vc m h == .eq && (l.il || r.ih)
  | _, _ => false

def touchR (l r : RM) : Bool := touchHi l r || touchLo l r

@[simp] theorem orElse_boolT_false (x : Bool) (bb : Bool) :
    Except.orElse (.ok (boolT x)) (.ok (.atom "false")) bb = .ok (boolT x) := by
  cases x <;> rfl

/-- `successor_edges?/2`: `l` includes its maximum and `r` includes the version
right after it as its minimum. -/
def succE (l r : RM) : Bool :=
  l.ih && r.il && match l.hi, r.lo with
    | some h, some m => predEq m h
    | _, _ => false

/-- `Constraint.edges_touch?/2`. -/
def touchS (l r : RM) : Bool := touchR l r || succE l r || succE r l

theorem pred_eq_code (D : Dispatcher) (b a : VS) (hb : VOK b) :
    (do let p ← Elixir.HexSolver.Constraints.Range.«predecessor/1» D b.term
        Erlang.erlang.«==/2» p a.term) = .ok (boolT (predEq b a)) := by
  simp only [predecessor_code D b hb.2.2.2, bind, Except.bind, predEq]
  cases predV b with
  | none =>
    obtain ⟨a1, a2, a3, a4⟩ := a
    exact nil_eq_ver a1 a2 a3 a4
  | some p => exact ver_eq_ver p a

open Elixir.HexSolver in
theorem successor_edges_code (D : Dispatcher) (l r : RM) (hr : r.ok) :
    Constraint.«successor_edges?/2» D l.term r.term = .ok (boolT (succE l r)) := by
  simp only [Constraint.«successor_edges?/2»]
  hs_maps
  obtain ⟨lo, hi, il, ih, a1⟩ := l
  obtain ⟨lo', hi', il', ih', a2⟩ := r
  obtain ⟨hlo, -⟩ := hr
  simp only [succE]
  cases ih <;> cases il' <;> simp only [boolT, andAlso_false, andAlso_true, Bool.false_and, Bool.and_false,
    Bool.true_and] <;> try rfl
  cases hi <;> cases lo' <;> simp only [bterm, nil_ne_nil, ver_ne_atom, Term.«true», Term.«false», andAlso_false,
    andAlso_true] <;> try rfl
  exact pred_eq_code D _ _ hlo

open Elixir.HexSolver in
theorem touch_code (D : Dispatcher) (l r : RM) (hl : l.ok) (hr : r.ok) :
    Constraint.«edges_touch?/2» D l.term r.term = .ok (boolT (touchS l r)) := by
  simp only [Constraint.«edges_touch?/2», successor_edges_code D l r hr, successor_edges_code D r l hl]
  simp only [touchS]
  generalize succE l r = s1
  generalize succE r l = s2
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_maps
  cases hi <;> cases lo' <;> cases lo <;> cases hi' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [touchR, touchHi, touchLo, vc, VS.key]) <;> hs_ord <;> simp

theorem touch_test_code (l r : RM) : «edges_touch?/2» l.term r.term = .ok (boolT (touchR l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [«edges_touch?/2»]
  hs_maps
  cases hi <;> cases lo' <;> cases lo <;> cases hi' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [touchR, touchHi, touchLo, vc, VS.key]) <;> hs_ord <;> simp

/-- `Constraint.allows_any?/2` on two ranges. -/
def anyR (l r : RM) : Bool := !slower r l && !slower l r

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem any_code (D : Dispatcher) (l r : RM) :
    Constraint.«allows_any?/2» D l.term r.term = .ok (boolT (anyR l r)) := by
  rw [Constraint.«allows_any?/2».eq_def]
  hs_maps
  simp only [Range.«strictly_higher?/2», slower_code]
  cases h1 : slower r l <;> cases h2 : slower l r <;> simp [anyR, h1, h2] <;> rfl

/-- The range from the lower minimum to the higher maximum of `l` and `r`. -/
def unionR (l r : RM) : RM :=
  let mn := if alower l r then l else r
  let mx := if ahigher l r then l else r
  ⟨mn.lo, mx.hi, mn.il, mx.ih, false⟩

set_option linter.unusedSimpArgs false in
open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem union_code (D : Dispatcher) (l r : RM) (hl : l.ok) (hr : r.ok) (h : (anyR l r || touchS l r) = true) :
    Constraint.«union/2» D l.term r.term = .ok (unionR l r).term := by
  simp only [Constraint.«union/2»]
  hs_maps
  simp only [touch_code D l r hl hr, any_code, alower_code, ahigher_code]
  hs_bool
  revert h
  cases touchS l r <;> cases anyR l r <;>
    simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, imp_false, not_true, forall_const, boolT,
      not_boolT] <;>
    cases hal : alower l r <;> cases hah : ahigher l r <;>
    (try simp only [hal, hah, ite_true, ite_false, Bool.false_eq_true, Erlang.erlang.«not/1», bind, Except.bind]) <;>
    (try hs_maps) <;> simp [unionR, hal, hah]

theorem low_union (l r : RM) (v : VS) :
    lowOK (if alower l r then l else r).lo (if alower l r then l else r).il v =
      (lowOK l.lo l.il v || lowOK r.lo r.il v) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo' ++ [v.key])
  split <;> rename_i hal <;> revert hal <;> cases lo <;> cases lo' <;> cases il <;> cases il' <;>
    (try simp only [alower, lowOK]) <;> hs_rank <;> intro hal <;> hs_omega

theorem high_union (l r : RM) (v : VS) :
    highOK (if ahigher l r then l else r).hi (if ahigher l r then l else r).ih v =
      (highOK l.hi l.ih v || highOK r.hi r.ih v) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys hi' ++ [v.key])
  split <;> rename_i hah <;> revert hah <;> cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    (try simp only [ahigher, highOK]) <;> hs_rank <;> intro hah <;> hs_omega

theorem gap_slower (l r : RM) (v : VS) (h : slower l r = false) :
    (highOK l.hi l.ih v || lowOK r.lo r.il v) = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo' ++ [v.key])
  revert h
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;>
    (try simp only [slower, highOK, lowOK]) <;> hs_rank <;> intro h <;> hs_omega

theorem gap_touchHi (l r : RM) (v : VS) (h : touchHi l r = true) :
    (highOK l.hi l.ih v || lowOK r.lo r.il v) = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo' ++ [v.key])
  revert h
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;>
    (try simp only [touchHi, highOK, lowOK]) <;> hs_rank <;> intro h <;> hs_omega

theorem gap_touchLo (l r : RM) (v : VS) (lv : validR l = true) (h : touchLo l r = true)
    (low : lowOK l.lo l.il v = true) (high : highOK r.hi r.ih v = true) : highOK l.hi l.ih v = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys hi ++ okeys hi' ++ [v.key])
  revert lv h low high
  cases lo <;> cases hi <;> cases hi' <;> cases il <;> cases ih <;> cases ih' <;>
    (try simp only [touchLo, validR, highOK, lowOK]) <;> hs_rank <;> intro lv h low high <;> hs_omega

theorem succ_parts {l r : RM} (lk : l.ok) (rk : r.ok) (h : succE l r = true) :
    ∃ a, l.hi = some a ∧ r.lo = some (nextV a) ∧ l.ih = true ∧ r.il = true := by
  obtain ⟨lo, hi, il, ih, a1⟩ := l
  obtain ⟨lo', hi', il', ih', a2⟩ := r
  simp only [succE, Bool.and_eq_true] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  cases hi with
  | none => simp at h
  | some a =>
    cases lo' with
    | none => simp at h
    | some m =>
      have e := (predEq_iff (show VOK a from lk.2) (show VOK m from rk.1)).mp h
      subst e
      exact ⟨a, rfl, rfl, rfl, rfl⟩

theorem gap_succ (l r : RM) (v : VS) (hv : VOK v) (lk : l.ok) (rk : r.ok) (h : succE l r = true) :
    (highOK l.hi l.ih v || lowOK r.lo r.il v) = true := by
  obtain ⟨a, h1, h2, h3, h4⟩ := succ_parts lk rk h
  have ha : VOK a := by have := lk.2; rw [h1] at this; exact this
  rw [h1, h2, h3, h4]
  have := next_iff a v ha.2.2.2 hv.2.2.2
  simp only [highOK, lowOK]
  rw [vc_swap v a]
  revert this
  cases vc a v <;> cases vc (nextV a) v <;> simp [Ordering.swap]

theorem gap_succ' (l r : RM) (v : VS) (hv : VOK v) (lk : l.ok) (rk : r.ok) (h : succE r l = true)
    (low : lowOK l.lo l.il v = true) (high : highOK r.hi r.ih v = true) : False := by
  obtain ⟨a, h1, h2, h3, h4⟩ := succ_parts rk lk h
  have ha : VOK a := by have := rk.2; rw [h1] at this; exact this
  rw [h1, h3] at high
  rw [h2, h4] at low
  have := next_iff a v ha.2.2.2 hv.2.2.2
  simp only [highOK, lowOK] at low high
  rw [vc_swap v a] at high
  revert this low high
  cases vc a v <;> cases vc (nextV a) v <;> simp [Ordering.swap]

/-- A version above `l` and below `r` lies in a gap between them, which
overlapping or touching valid ranges do not have. -/
theorem no_gap (l r : RM) (v : VS) (hv : VOK v) (lk : l.ok) (rk : r.ok) (lv : validR l = true)
    (h : (anyR l r || touchS l r) = true) (low : lowOK l.lo l.il v = true) (high : highOK r.hi r.ih v = true) :
    (highOK l.hi l.ih v || lowOK r.lo r.il v) = true := by
  simp only [anyR, touchS, touchR, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨_, s⟩ | ((t | t) | t) | t
  · exact gap_slower l r v s
  · exact gap_touchHi l r v t
  · simp [gap_touchLo l r v lv t low high]
  · exact gap_succ l r v hv lk rk t
  · exact (gap_succ' l r v hv lk rk t low high).elim

theorem vc_beq_comm (a b : VS) : (vc a b == .eq) = (vc b a == .eq) := by
  unfold vc; rw [tcmp_swap]; cases tcmp b.key a.key <;> rfl

theorem touchHi_comm (l r : RM) : touchHi r l = touchLo l r := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [touchHi, touchLo]
  cases lo <;> cases hi' <;> (try rfl)
  dsimp only
  rw [vc_beq_comm, Bool.or_comm]

theorem meet_comm (l r : RM) : (anyR r l || touchS r l) = (anyR l r || touchS l r) := by
  have touchLo_comm : touchLo r l = touchHi l r := (touchHi_comm r l).symm
  rw [anyR, anyR, Bool.and_comm, touchS, touchS, touchR, touchR, touchHi_comm, touchLo_comm]
  ac_rfl

theorem union_model (l r : RM) (v : VS) (hv : VOK v) (lk : l.ok) (rk : r.ok) (lv : validR l = true)
    (rv : validR r = true) (h : (anyR l r || touchS l r) = true) :
    allowsR (unionR l r) v = (allowsR l v || allowsR r v) := by
  have low := low_union l r v
  have high := high_union l r v
  simp only [unionR, allowsR] at low high ⊢
  rw [low, high]
  have g1 := no_gap l r v hv lk rk lv h
  have g2 := no_gap r l v hv rk lk rv (by rw [meet_comm]; exact h)
  revert g1 g2
  cases lowOK l.lo l.il v <;> cases highOK l.hi l.ih v <;> cases lowOK r.lo r.il v <;>
    cases highOK r.hi r.ih v <;> simp

theorem alower_asymm (l r : RM) (h : alower l r = true) : alower r l = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo')
  revert h
  cases lo <;> cases lo' <;> cases il <;> cases il' <;> (try simp only [alower]) <;> hs_rank <;> intro h <;> hs_omega

/-- A valid range keeps valid when its minimum moves down to a lower one. -/
theorem valid_join (a b : RM) (bv : validR b = true) (al : alower b a = false) :
    validR ⟨a.lo, b.hi, a.il, b.ih, false⟩ = true := by
  obtain ⟨lo, hi, il, ih⟩ := a
  obtain ⟨lo', hi', il', ih'⟩ := b
  hs_keys (okeys lo ++ okeys lo' ++ okeys hi')
  revert bv al
  cases lo <;> cases lo' <;> cases hi' <;> cases il <;> cases il' <;> cases ih' <;>
    (try simp only [alower, validR]) <;> hs_rank <;> intro bv al <;> hs_omega

theorem unionR_valid (l r : RM) (lv : validR l = true) (rv : validR r = true) : validR (unionR l r) = true := by
  simp only [unionR]
  cases al : alower l r <;> cases ah : ahigher l r <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · exact rv
  · exact valid_join r l lv al
  · exact valid_join l r rv (alower_asymm l r al)
  · exact lv

open Elixir.HexSolver.Constraints in
theorem union_range_allows (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_range_allows:requires/3» Erlang.program.fun_table depth left right version =
        .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_range_allows:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_range_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, hv⟩, meet⟩ := requires
  obtain ⟨l, hl, lv, lk, -⟩ := range_rm hl
  obtain ⟨r, hr, rv, rk, -⟩ := range_rm hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  simp only [hl, hr, bind, Except.bind, any_code, touch_test_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at meet
  have meet' : (anyR l r || touchS l r) = true := by
    simp only [touchS, Bool.or_eq_true] at meet ⊢; rcases meet with h | h <;> simp [h]
  refine from_depth_one fun n => ?_
  have ca := allows_code (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (unionR l r) w
  rw [union_model l r w wk lk rk lv rv meet'] at ca
  simp only [Lynx.apply_eq, «union_range_allows:ensures/3», hl, hr, hw, bind, Except.bind,
    union_code _ l r lk rk meet',
    ca, allows_code, orElse_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

open Elixir.HexSolver.Constraints in
theorem union_range_valid (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_range_valid:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_range_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_range_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, meet⟩ := requires
  obtain ⟨l, hl, lv, lk, -⟩ := range_rm hl
  obtain ⟨r, hr, rv, rk, -⟩ := range_rm hr
  simp only [hl, hr, bind, Except.bind, any_code, touch_test_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at meet
  have meet' : (anyR l r || touchS l r) = true := by
    simp only [touchS, Bool.or_eq_true] at meet ⊢; rcases meet with h | h <;> simp [h]
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «union_range_valid:ensures/2», hl, hr, bind, Except.bind, union_code _ l r lk rk meet',
    valid_code, unionR_valid l r lv rv]
  rfl

/-! ### A range and a version -/

/-- Exact equality `=:=`, which pinned matches use. -/
def exB (a b : Term) : Bool := Term.equalExact (Term.fuel a b) a b

theorem exact_code (a b : Term) : Erlang.erlang.«=:=/2» a b = .ok (boolT (exB a b)) := by
  unfold Erlang.erlang.«=:=/2» exB
  cases Term.equalExact (Term.fuel a b) a b <;> rfl

open Elixir.HexSolver in
theorem union_version_code (D : Dispatcher) (l : RM) (x : VS) (lk : l.ok) :
    Constraint.«union/2» D l.term x.term =
      if allowsR l x then .ok l.term
      else if exB (bterm l.lo) x.term then .ok (normR { l with il := true }).term
      else if exB (bterm l.hi) x.term then .ok (normR { l with ih := true }).term
      else Constraint.«union/1» D (Term.list [l.term, x.term]) := by
  simp only [Constraint.«union/2»]
  hs_maps
  simp only [allows_code, exact_code]
  have n1 := normalize_code D { l with il := true } lk.1 lk.2
  have n2 := normalize_code D { l with ih := true } lk.1 lk.2
  cases allowsR l x <;> cases exB (bterm l.lo) x.term <;> cases exB (bterm l.hi) x.term <;>
    simp [Term.isMember, rm_update_il l true, rm_update_ih l true, n1, n2]

theorem edge_code (l : RM) (x : VS) :
    «edge?/2» l.term x.term = .ok (boolT (exB (bterm l.lo) x.term || exB (bterm l.hi) x.term)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  simp only [«edge?/2»]
  hs_maps
  simp only [exact_code, orElse_ok_boolT]

theorem nil_exB (x : VS) : exB (.atom "nil") x.term = false := by
  obtain ⟨a, b, c, p⟩ := x
  simp [exB]
  try (rw [Term.compareExact_step]; simp [Term.Compare.compareStep])

theorem exB_vc {w x : VS} (h : exB w.term x.term = true) : vc w x = .eq := by
  obtain ⟨a, b, c, p⟩ := w
  obtain ⟨a', b', c', p'⟩ := x
  have e := version_eq a b c p a' b' c' p'
  simp only [exB, Term.equalExact_eq_decide, decide_eq_true_eq] at h
  have q := Term.compare_eq_of_compareExact_eq _ _ h
  simp only [Erlang.erlang.«==/2», Term.equal_eq_decide] at e
  simp only [VS.term] at q
  simp only [q, decide_true, ite_true, Except.ok.injEq] at e
  simp only [vc, VS.key]
  by_cases t : tcmp (key a b c p) (key a' b' c' p') = .eq
  · exact t
  · simp [t, Term.«true», Term.«false»] at e

theorem version_allowed (l : RM) (x v : VS) (h : allowsR l x = true) :
    (allowsR l v || vc v x == .eq) = allowsR l v := by
  obtain ⟨lo, hi, il, ih⟩ := l
  hs_keys (okeys lo ++ okeys hi ++ [x.key, v.key])
  revert h
  cases lo <;> cases hi <;> cases il <;> cases ih <;>
    (try simp only [allowsR, lowOK, highOK]) <;> hs_rank <;> intro h <;> hs_omega

theorem version_min (l : RM) (w x v : VS) (lv : validR l = true) (h : allowsR l x = false)
    (lo : l.lo = some w) (e : vc w x = .eq) :
    allowsR { l with il := true } v = (allowsR l v || vc v x == .eq) := by
  obtain ⟨lo', hi, il, ih⟩ := l
  simp only at lo
  subst lo
  hs_keys (okeys hi ++ [w.key, x.key, v.key])
  revert lv h e
  cases hi <;> cases il <;> cases ih <;>
    (try simp only [allowsR, validR, lowOK, highOK]) <;> hs_rank <;> intro lv h e <;> hs_omega

theorem version_max (l : RM) (w x v : VS) (lv : validR l = true) (h : allowsR l x = false)
    (hi : l.hi = some w) (e : vc w x = .eq) :
    allowsR { l with ih := true } v = (allowsR l v || vc v x == .eq) := by
  obtain ⟨lo, hi', il, ih⟩ := l
  simp only at hi
  subst hi
  hs_keys (okeys lo ++ [w.key, x.key, v.key])
  revert lv h e
  cases lo <;> cases il <;> cases ih <;>
    (try simp only [allowsR, validR, lowOK, highOK]) <;> hs_rank <;> intro lv h e <;> hs_omega

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem union_version_model (D : Dispatcher) (l : RM) (x v : VS) (lk : l.ok) (hv : VOK v) (lv : validR l = true)
    (near : (allowsR l x || (exB (bterm l.lo) x.term || exB (bterm l.hi) x.term)) = true) :
    ∃ t, Constraint.«union/2» D l.term x.term = .ok t ∧
      Constraint.«allows?/2» D t v.term = .ok (boolT (allowsR l v || vc v x == .eq)) ∧
      (t = l.term ∨ t = (normR { l with il := true }).term ∨ t = (normR { l with ih := true }).term) := by
  rw [union_version_code D l x lk]
  by_cases a : allowsR l x = true
  · exact ⟨l.term, by simp only [a, ite_true], by rw [allows_code, version_allowed l x v a], .inl rfl⟩
  · simp only [a, Bool.false_or] at near
    simp only [a, Bool.false_eq_true, ite_false]
    by_cases m : exB (bterm l.lo) x.term = true
    · obtain ⟨lo, hi, il, ih, alt⟩ := l
      cases lo with
      | none => simp [nil_exB] at m
      | some w =>
        refine ⟨_, by simp only [m, ite_true], ?_, .inr (.inl rfl)⟩
        rw [constraint_allows_code]
        dsimp only
        rw [allows_normR ⟨some w, hi, true, ih, alt⟩ lk.1 lk.2 v hv,
          version_min _ w x v lv (by simpa using a) rfl (exB_vc m)]
    · simp only [m, Bool.false_or] at near
      obtain ⟨lo, hi, il, ih, alt⟩ := l
      cases hi with
      | none => simp [nil_exB] at near
      | some w =>
        refine ⟨_, by simp only [m, near, Bool.false_eq_true, ite_true, ite_false], ?_, .inr (.inr rfl)⟩
        rw [constraint_allows_code]
        dsimp only
        rw [allows_normR ⟨lo, some w, il, true, alt⟩ lk.1 lk.2 v hv,
          version_max _ w x v lv (by simpa using a) rfl (exB_vc near)]

theorem valid_of_allows (r : RM) (v : VS) (h : allowsR r v = true) : validR r = true := by
  obtain ⟨lo, hi, il, ih⟩ := r
  hs_keys (okeys lo ++ okeys hi ++ [v.key])
  revert h
  cases lo <;> cases hi <;> cases il <;> cases ih <;>
    (try simp only [allowsR, validR, lowOK, highOK]) <;> hs_rank <;> intro h <;> hs_omega

theorem lowOK_incl {lo : Option VS} {il : Bool} {v : VS} (h : lowOK lo il v = true) : lowOK lo true v = true := by
  cases lo with
  | none => rfl
  | some a => simp only [lowOK] at h ⊢; split at h <;> simp_all

theorem highOK_incl' {hi : Option VS} {ih : Bool} {v : VS} (h : highOK hi ih v = true) :
    highOK hi true v = true := by
  cases hi with
  | none => rfl
  | some a => simp only [highOK] at h ⊢; split at h <;> simp_all

/-- Closing a bound of a canonical range keeps `normalize/1` returning a valid range. -/
theorem closed_valid (l r : RM) (lc : CanonR l) (lk : l.ok) (rk : r.ok)
    (sub : ∀ v, allowsR l v = true → allowsR r v = true) :
    ∃ y, normR r = .range y ∧ validR y = true := by
  obtain ⟨v, w, hv, hw, lt, av, aw⟩ := two_of_canon l lc lk
  have := range_of_two r rk v w hv hw lt (sub v av) (sub w aw)
  cases e : normR r with
  | range y =>
    refine ⟨y, rfl, valid_of_allows y v ?_⟩
    have := allows_normR r rk.1 rk.2 v hv
    rw [e] at this
    simpa [allowsC, sub v av] using this
  | _ => rw [e] at this; cases this

open Elixir.HexSolver.Constraints in
theorem union_version_allows (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_version_allows:requires/3» Erlang.program.fun_table depth left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_version_allows:ensures/3» Erlang.program.fun_table depth left right version = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_version_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hx⟩, hv⟩, near⟩ := requires
  obtain ⟨l, hl, lv, lk, -⟩ := range_rm hl
  obtain ⟨x, hx, -⟩ := version_vs hx
  obtain ⟨w, hw, wk⟩ := version_vs hv
  simp only [hl, hx, bind, Except.bind, allows_code, edge_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at near
  refine from_depth_one fun n => ?_
  obtain ⟨t, ht, ta, -⟩ := union_version_model (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) l x w lk wk lv
    near
  simp only [Lynx.apply_eq, «union_version_allows:ensures/3», hl, hx, hw, bind, Except.bind, ht, ta, allows_code,
    elixir_compare, ordAtom_eq_eq, orElse_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

open Elixir.HexSolver.Constraints in
theorem union_version_valid (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_version_valid:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_version_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_version_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, cl⟩, hx⟩, near⟩ := requires
  obtain ⟨l, hl, lv, lk, -, lc⟩ := range_canon hl cl
  obtain ⟨x, hx, xk⟩ := version_vs hx
  simp only [hl, hx, bind, Except.bind, allows_code, edge_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at near
  refine from_depth_one fun n => ?_
  obtain ⟨t, ht, -, tt⟩ := union_version_model (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) l x x lk xk lv
    near
  simp only [Lynx.apply_eq, «union_version_valid:ensures/2», hl, hx, bind, Except.bind, ht]
  rcases tt with rfl | rfl | rfl
  · rw [valid_code, lv]; rfl
  · obtain ⟨y, e, yv⟩ := closed_valid l { l with il := true } lc lk lk
      (fun v h => by simp only [allowsR, Bool.and_eq_true] at h ⊢; exact ⟨lowOK_incl h.1, h.2⟩)
    rw [e]; show Range.«valid?/1» y.term = _; rw [valid_code, yv]; rfl
  · obtain ⟨y, e, yv⟩ := closed_valid l { l with ih := true } lc lk lk
      (fun v h => by simp only [allowsR, Bool.and_eq_true] at h ⊢; exact ⟨h.1, highOK_incl' h.2⟩)
    rw [e]; show Range.«valid?/1» y.term = _; rw [valid_code, yv]; rfl

end HexSolverLaws