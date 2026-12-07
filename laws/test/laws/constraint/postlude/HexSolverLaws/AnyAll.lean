module

public import HexSolverLaws.Range

@[expose] public section

open Lynx

/-!
Laws about `HexSolver.Constraint.allows_any?/2` and `allows_all?/2` on two
ranges, proven with the model in `HexSolverLaws.Range`. `allows_all?/2` is related to
the term equality of the results of `intersect/2` and `normalize/1`, which `ceq`
models. `normalize/1` matches equal bounds exactly, so the versions involved have
integer and binary pre-release identifiers, as `version?/1` requires.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem allows_any_code (D : Dispatcher) (l r : RM) :
    Constraint.«allows_any?/2» D l.term r.term = .ok (boolT (!slower r l && !slower l r)) := by
  rw [Constraint.«allows_any?/2».eq_def]
  hs_maps
  simp only [Range.«strictly_higher?/2», slower_code]
  cases slower r l <;> cases slower l r <;> rfl

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem allows_all_code (D D' : Dispatcher) (hD : D.inner = some D') (l r : RM) :
    Constraint.«allows_all?/2» D l.term r.term = .ok (boolT (!alower r l && !ahigher r l)) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [Constraint.«allows_all?/2»]
  hs_maps
  simp only [alower_code, ahigher_code]
  cases alower r l <;> cases ahigher r l <;> rfl

/-- Whether a model is the empty constraint. -/
def CM.isEmpty : CM → Bool
  | .empty => true
  | _ => false

theorem intersect_empty (l r : RM) (c : CM) (h : intersectR l r = some c) :
    c.isEmpty = (slower l r || slower r l) := by
  unfold intersectR at h
  by_cases hs : (slower l r || slower r l) = true
  · simp only [hs, ite_true, Option.some.injEq] at h
    subst h; exact hs.symm
  · simp only [hs, Bool.false_eq_true, ite_false] at h
    rw [Bool.not_eq_true] at hs
    rw [hs]
    generalize (if alower l r then r.lo else l.lo) = mn at h
    generalize (if ahigher l r then r.hi else l.hi) = mx at h
    generalize (if alower l r then r.il else l.il) = imn at h
    generalize (if ahigher l r then r.ih else l.ih) = imx at h
    cases mn <;> cases mx <;> simp only [Option.some.injEq] at h <;> try (subst h; rfl)
    split at h <;> (try split at h) <;> cases h <;> rfl

open Elixir.HexSolver.Constraints in
theorem allows_any_intersect (left right : Term)
    (requires : «allows_any_intersect:requires/2» left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_intersect:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  simp only [«allows_any_intersect:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨l, hl, lv⟩ := range_rm hl
  obtain ⟨r, hr, rv⟩ := range_rm hr
  obtain ⟨c, hc, -⟩ := intersect_model l r ((0, 0, 0, .nil) : VS) lv rv
  have he := intersect_empty l r c hc
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «allows_any_intersect:ensures/2», hl, hr, bind, Except.bind, allows_any_code,
    intersect_code _ _ (ofTable_inner _ n) l r c hc]
  revert he
  cases c <;> cases slower l r <;> cases slower r l <;> intro he <;> simp only [CM.isEmpty] at he <;> hs_maps <;>
    simp [Erlang.erlang.«==/2»] at he ⊢

theorem low_sub (l r : RM) (v : VS) (h : alower r l = false) (hv : lowOK r.lo r.il v = true) :
    lowOK l.lo l.il v = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo' ++ [v.key])
  revert h hv
  cases lo <;> cases lo' <;> cases il <;> cases il' <;>
    (try simp only [alower, lowOK]) <;> hs_rank <;> intro h hv <;> hs_omega

theorem high_sub (l r : RM) (v : VS) (h : ahigher r l = false) (hv : highOK r.hi r.ih v = true) :
    highOK l.hi l.ih v = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys hi' ++ [v.key])
  revert h hv
  cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    (try simp only [ahigher, highOK]) <;> hs_rank <;> intro h hv <;> hs_omega

open Elixir.HexSolver.Constraints in
theorem allows_all_sound (left right version : Term)
    (requires : «allows_all_sound:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_sound:ensures/3» Erlang.program.fun_table depth left right version = .ok Term.true := by
  simp only [«allows_all_sound:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨l, hl, -⟩ := range_rm hl
  obtain ⟨r, hr, -⟩ := range_rm hr
  obtain ⟨w, hw⟩ := version_vs hv
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «allows_all_sound:ensures/3», hl, hr, hw, bind, Except.bind,
    allows_all_code _ _ (ofTable_inner _ n), allows_code, andAlso_ok_boolT]
  cases ha : alower r l <;> cases hh : ahigher r l <;> cases hrv : allowsR r w <;>
    simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false] <;>
    try rfl
  simp only [allowsR, Bool.and_eq_true] at hrv
  have := low_sub l r w ha hrv.1
  have := high_sub l r w hh hrv.2
  simp [allowsR, *]

/-- Pre-release identifiers as `version?/1` accepts them: integers and binaries. -/
inductive PreOK : Term → Prop
  | nil : PreOK .nil
  | int (n : Int) {t : Term} : PreOK t → PreOK (.cons (.integer n) t)
  | bin (b : ByteArray) (v) {t : Term} : PreOK t → PreOK (.cons (.bitstring b 0 v) t)

theorem pre_ok : ∀ {p : Term}, «pre?/1» p = .ok Term.true → PreOK p
  | .nil, _ => .nil
  | .cons x t, h => by
    rw [«pre?/1».eq_def] at h
    simp only [Term.«true», Except.andAlso_eq_true, Except.orElse_eq_true] at h
    obtain ⟨hx, ht⟩ := h
    have pt := pre_ok ht
    cases x <;> simp [«non_neg_integer?/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«is_binary/1»] at hx
    · exact .int _ pt
    · rename_i b lb v
      split at hx
      · rename_i heq
        cases heq
        exact .bin _ _ pt
      · simp at hx
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function _ _ _ _ _, h | .pid _, h
  | .tuple _, h | .map _, h | .bitstring _ _ _, h => by
    rw [«pre?/1».eq_def] at h; simp at h

theorem pre_eq {p q : Term} (hp : PreOK p) (hq : PreOK q) (h : tcmp p q = .eq) : p = q := by
  induction hp generalizing q with
  | nil =>
    cases hq with
    | nil => rfl
    | _ => unfold tcmp at h; rw [Term.compare_step] at h; simp [Term.Compare.compareStep] at h
  | int n _ ih =>
    cases hq with
    | nil => unfold tcmp at h; rw [Term.compare_step] at h; simp [Term.Compare.compareStep] at h
    | int m hu =>
      unfold tcmp at h
      rw [Term.compare_cons, Ordering.then_eq_eq] at h
      simp only [Term.compare_integers, Int.compare_eq_eq] at h
      rw [h.1, ih hu h.2]
    | bin b v hu =>
      unfold tcmp at h
      rw [Term.compare_cons, Ordering.then_eq_eq, Term.compare_step] at h
      simp [Term.Compare.compareStep] at h
  | bin b v _ ih =>
    cases hq with
    | nil => unfold tcmp at h; rw [Term.compare_step] at h; simp [Term.Compare.compareStep] at h
    | int m hu =>
      unfold tcmp at h
      rw [Term.compare_cons, Ordering.then_eq_eq, Term.compare_step] at h
      simp [Term.Compare.compareStep] at h
    | bin b' v' hu =>
      unfold tcmp at h
      rw [Term.compare_cons, Ordering.then_eq_eq] at h
      obtain ⟨hb, ht⟩ := h
      rw [Term.compare_step] at hb
      simp only [Term.Compare.compareStep] at hb
      have bits := Std.LawfulEqCmp.eq_of_compare hb
      have same : b = b' := by
        rw [← Term.Bitstring.pack_toBits_aligned b, ← Term.Bitstring.pack_toBits_aligned b', bits]
      subst same
      rw [ih hu ht]

/-- A missing bound, or a bound with valid pre-release identifiers. -/
def bok : Option VS → Prop
  | none => True
  | some v => PreOK v.2.2.2

theorem ver_exact (a b : VS) (ha : PreOK a.2.2.2) (hb : PreOK b.2.2.2) :
    Erlang.erlang.«=:=/2» a.term b.term = .ok (boolT (vc a b == .eq)) := by
  by_cases e : vc a b = .eq
  · obtain ⟨a1, a2, a3, p⟩ := a
    obtain ⟨b1, b2, b3, q⟩ := b
    have e' := e
    simp only [vc, VS.key, key_eq_iff] at e'
    obtain ⟨rfl, rfl, rfl, hpq⟩ := e'
    have := pre_eq ha hb hpq
    subst this
    simp [Erlang.erlang.«=:=/2», e]
  · obtain ⟨a1, a2, a3, p⟩ := a
    obtain ⟨b1, b2, b3, q⟩ := b
    have ne := version_eq a1 a2 a3 p b1 b2 b3 q
    simp only [vc, VS.key] at e
    simp only [e, ite_false, Erlang.erlang.«==/2», Except.ok.injEq] at ne
    have nc : ¬ Term.compare (Term.fuel (ver a1 a2 a3 p) (ver b1 b2 b3 q)) (ver a1 a2 a3 p) (ver b1 b2 b3 q) = .eq := by
      intro c; simp [c] at ne
    have nx : ¬ Term.compareExact (Term.fuel (ver a1 a2 a3 p) (ver b1 b2 b3 q)) (ver a1 a2 a3 p) (ver b1 b2 b3 q) = .eq :=
      fun x => nc (Term.compare_eq_of_compareExact_eq _ _ x)
    have f : (tcmp (key a1 a2 a3 p) (key b1 b2 b3 q) == .eq) = false := by simpa using e
    simp [Erlang.erlang.«=:=/2», nx, vc, VS.key, f]

/-- A missing bound is exclusive. -/
def canonR (l : RM) : Bool := (l.lo.isSome || !l.il) && (l.hi.isSome || !l.ih)

theorem version_pre {v : Term} (h : «version?/1» v = .ok Term.true) :
    ∃ a b c p, v = .tuple #[.integer a, .integer b, .integer c, p] ∧ PreOK p := by
  rw [«version?/1».eq_def] at h
  split at h
  · rename_i a b c p
    simp only [Term.«true», Except.andAlso_eq_true, «non_neg_integer?/1»] at h
    obtain ⟨⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, ⟨hc, _⟩⟩, hp⟩ := h
    cases a <;> simp [Erlang.erlang.«is_integer/1»] at ha
    cases b <;> simp [Erlang.erlang.«is_integer/1»] at hb
    cases c <;> simp [Erlang.erlang.«is_integer/1»] at hc
    exact ⟨_, _, _, p, rfl, pre_ok hp⟩
  · simp at h

theorem bound_pre {b : Term} (h : «bound?/1» b = .ok Term.true) :
    ∃ o : Option VS, «bound/1» b = .ok (bterm o) ∧ bok o ∧ (o = none → b = .atom "nil") := by
  rw [«bound?/1».eq_def] at h
  split at h
  · exact ⟨none, rfl, trivial, fun _ => rfl⟩
  · obtain ⟨a, b, c, p, rfl, hp⟩ := version_pre h
    exact ⟨some (a, b, c, p), rfl, hp, fun h => nomatch h⟩

theorem range_canon {r : Term} (h : «range?/1» r = .ok Term.true) (hc : «canonical?/1» r = .ok Term.true) :
    ∃ l : RM, «range/1» r = .ok l.term ∧ validR l = true ∧ canonR l = true ∧ bok l.lo ∧ bok l.hi := by
  obtain ⟨mn, mx, im, iM, rfl, hn, hx, hi, hI, hv⟩ := range_spec h
  obtain ⟨lo, hlo, plo, nlo⟩ := bound_pre hn
  obtain ⟨hi', hhi, phi, nhi⟩ := bound_pre hx
  obtain ⟨il, rfl⟩ := bool_opt hi
  obtain ⟨ih, rfl⟩ := bool_opt hI
  have built : «range/1» (.tuple #[mn, mx, boolT il, boolT ih]) = .ok (RM.term ⟨lo, hi', il, ih⟩) := by
    simp only [«range/1», hlo, hhi]
    rfl
  refine ⟨⟨lo, hi', il, ih⟩, built, ?_, ?_, plo, phi⟩
  · rw [built] at hv
    have := valid_code ⟨lo, hi', il, ih⟩
    simp only [bind, Except.bind] at hv
    rw [this] at hv
    cases h : validR ⟨lo, hi', il, ih⟩ <;> simp_all
  · simp only [«canonical?/1», Term.«true», Except.andAlso_eq_true, Except.orElse_eq_true] at hc
    obtain ⟨c1, c2⟩ := hc
    simp only [canonR, Bool.and_eq_true, Bool.or_eq_true, Option.isSome]
    constructor
    · cases lo with
      | some => exact .inl rfl
      | none => rw [nlo rfl] at c1; cases il <;> simp_all [Erlang.erlang.«/=/2», Erlang.erlang.«not/1»]
    · cases hi' with
      | some => exact .inl rfl
      | none => rw [nhi rfl] at c2; cases ih <;> simp_all [Erlang.erlang.«/=/2», Erlang.erlang.«not/1»]

/-- The model of `normalize/1` on a range. -/
def normR (r : RM) : CM :=
  match r.lo, r.hi with
  | some a, some b => if r.il && r.ih && vc a b == .eq then .ver b else .range r
  | _, _ => .range r

@[simp] theorem guard_ok_boolT {α} (x : Bool) (body next : Unit → Except Exception α) :
    Except.guard (.ok (boolT x)) body next = if x then body () else next () := by
  cases x <;> rfl

open Elixir.HexSolver.Constraints in
theorem normalize_code (r : RM) (rc : canonR r = true) (lp : bok r.lo) (hp : bok r.hi) :
    Range.«normalize/1» r.term = .ok (normR r).term := by
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only [Range.«normalize/1»]
  hs_maps
  cases lo <;> cases hi <;> cases il <;> cases ih <;> simp [canonR] at rc <;>
    simp only [bterm, normR] <;>
    try rfl
  rename_i a b
  have ne : Erlang.erlang.«/=/2» b.term (.atom "nil") = .ok Term.true := by
    simp [Erlang.erlang.«/=/2»]
    try (rw [Term.compare_step]; simp [Term.Compare.compareStep])
  rw [ver_exact a b lp hp]
  simp only [ne]
  cases vc a b == .eq <;> rfl

/-- Term equality of two bounds. -/
def oeq : Option VS → Option VS → Bool
  | none, none => true
  | some a, some b => vc a b == .eq
  | _, _ => false

/-- Term equality of two ranges. -/
def req (x y : RM) : Bool := oeq x.lo y.lo && oeq x.hi y.hi && x.il == y.il && x.ih == y.ih

/-- The range `CM.any` stands for. -/
def RM.unbounded : RM := ⟨none, none, false, false⟩

/-- Term equality of two models. -/
def ceq : CM → CM → Bool
  | .empty, .empty => true
  | .ver a, .ver b => vc a b == .eq
  | .range x, .range y => req x y
  | .any, .any => true
  | .any, .range y => req .unbounded y
  | .range x, .any => req x .unbounded
  | _, _ => false

/-- Erlang's `==` holds between two terms. -/
abbrev teq (x y : Term) : Prop := Term.compare (Term.fuel x y) x y = .eq

theorem eq_code (x y : Term) : Erlang.erlang.«==/2» x y = .ok (if teq x y then Term.true else Term.false) := by
  simp [Erlang.erlang.«==/2»]

theorem teq_symm {x y : Term} (h : teq x y) : teq y x := by
  unfold teq at *; rw [Term.compare_swap, h]; rfl

theorem teq_congr {x y z : Term} (h : teq x y) : teq x z ↔ teq y z :=
  ⟨fun xz => Term.compare_eq_trans (teq_symm h) xz, fun yz => Term.compare_eq_trans h yz⟩

theorem teq_of_eq_code {x y : Term} {b : Bool} (h : Erlang.erlang.«==/2» x y = .ok (if b then Term.true else Term.false)) :
    teq x y ↔ b = true := by
  rw [eq_code] at h
  by_cases t : teq x y <;> cases b <;> simp_all <;> exact t

theorem bterm_teq (o o' : Option VS) : teq (bterm o) (bterm o') ↔ oeq o o' = true := by
  cases o with
  | none =>
    cases o' with
    | none => simp [oeq, teq]
    | some b =>
      obtain ⟨b1, b2, b3, q⟩ := b
      exact teq_of_eq_code (b := false) (nil_eq_ver b1 b2 b3 q)
  | some a =>
    obtain ⟨a1, a2, a3, p⟩ := a
    cases o' with
    | none => exact teq_of_eq_code (b := false) (ver_eq_nil a1 a2 a3 p)
    | some b =>
      obtain ⟨b1, b2, b3, q⟩ := b
      have := version_eq a1 a2 a3 p b1 b2 b3 q
      simp only [bterm, VS.term, oeq, vc, VS.key]
      apply teq_of_eq_code
      rw [this]
      by_cases e : tcmp (key a1 a2 a3 p) (key b1 b2 b3 q) = .eq <;> simp [e]

theorem boolT_teq (x y : Bool) : teq (boolT x) (boolT y) ↔ x = y := by
  cases x <;> cases y <;> simp [teq] <;> rw [Term.compare_step] <;> simp [Term.Compare.compareStep]

theorem range_teq (x y : RM) : teq x.term y.term ↔ req x y = true := by
  obtain ⟨lo, hi, il, ih⟩ := x
  obtain ⟨lo', hi', il', ih'⟩ := y
  simp only [req, Bool.and_eq_true, beq_iff_eq, ← bterm_teq]
  constructor
  · intro same
    have look := fun k => Term.lookup_of_map_compare_eq _ _ same k
    have mn := look (.atom "min")
    have mx := look (.atom "max")
    have im := look (.atom "include_min")
    have iM := look (.atom "include_max")
    simp only [Term.mapLookup, List.find?_cons, Term.equalExact_eq_decide,
      Term.compareExact_atoms] at mn mx im iM
    simp only [Std.LawfulEqOrd.compare_eq_iff_eq, String.reduceEq, decide_false, decide_true,
      Option.map_some, Option.rel_some_some] at mn mx im iM
    exact ⟨⟨⟨mn, mx⟩, (boolT_teq _ _).mp im⟩, (boolT_teq _ _).mp iM⟩
  · rintro ⟨⟨⟨hlo, hhi⟩, rfl⟩, rfl⟩
    apply Term.map_compare_eq_of_lookup
    intro k
    simp only [Term.mapLookup, List.find?_cons]
    repeat' split
    all_goals first
      | exact Option.Rel.none
      | exact Option.Rel.some (Term.compare_self _)
      | exact Option.Rel.some hlo
      | exact Option.Rel.some hhi
      | (simp_all; done)
    all_goals done

theorem struct_ne (a b : List (Term × Term)) (s t : String)
    (ha : Term.mapLookup a (.atom "__struct__") = some (.atom s))
    (hb : Term.mapLookup b (.atom "__struct__") = some (.atom t)) (ne : s ≠ t) :
    ¬ teq (.map a) (.map b) := by
  intro h
  have look := Term.lookup_of_map_compare_eq a b h (.atom "__struct__")
  rw [ha, hb, Option.rel_some_some, Term.compare_step] at look
  simp [Term.Compare.compareStep] at look
  exact ne look

theorem any_teq : teq CM.any.term RM.unbounded.term := by
  apply Term.map_compare_eq_of_lookup
  intro k
  simp only [Term.mapLookup, List.find?_cons]
  repeat' split
  all_goals first
    | exact Option.Rel.none
    | exact Option.Rel.some (Term.compare_self _)
    | (simp_all; done)

theorem teq_congr_right {x y z : Term} (h : teq y z) : teq x y ↔ teq x z :=
  ⟨fun xy => Term.compare_eq_trans xy h, fun xz => Term.compare_eq_trans xz (teq_symm h)⟩

macro "hs_struct" : tactic => `(tactic| (apply struct_ne <;> (try simp [Term.mapLookup]) <;> (try rfl) <;> decide))

theorem ceq_teq : ∀ c d : CM, teq c.term d.term ↔ ceq c d = true
  | .empty, .empty => iff_of_true (Term.compare_self _) rfl
  | .any, .any => iff_of_true (Term.compare_self _) rfl
  | .ver _, .ver _ => bterm_teq (some _) (some _)
  | .range _, .range _ => range_teq _ _
  | .any, .range _ => (teq_congr any_teq).trans (range_teq _ _)
  | .range _, .any => (teq_congr_right any_teq).trans (range_teq _ _)
  | .empty, .ver _ | .empty, .range _ | .empty, .any | .ver _, .empty | .ver _, .range _ | .ver _, .any
  | .range _, .empty | .range _, .ver _ | .any, .empty | .any, .ver _ =>
    iff_of_false (by hs_struct) (by simp [ceq])

theorem ceq_code (c d : CM) : Erlang.erlang.«==/2» c.term d.term = .ok (boolT (ceq c d)) := by
  rw [eq_code]
  have := ceq_teq c d
  by_cases t : teq c.term d.term <;> cases h : ceq c d <;> simp_all

/-- The candidate result of `intersect/2` built from the merged bounds. -/
def buildR (x : RM) : Option CM :=
  match x.lo, x.hi with
  | none, none => some .any
  | some a, some b =>
    if vc a b == .eq then (if x.il && x.ih then some (.ver a) else none)
    else some (.range x)
  | _, _ => some (.range x)

set_option hygiene false in
/-- `hs_rank` for the goal and every hypothesis. -/
macro "hs_rank_all" : tactic => `(tactic| (
  try simp only [okeys, List.nil_append, List.cons_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.singleton_append] at hf
  try simp only [vc, hf, true_or, or_true, Int.compare_eq_lt, Int.compare_eq_gt, Int.compare_eq_eq] at *
  clear hf
  hs_ranks f))

theorem normR_cases (r : RM) : normR r = .range r ∨ ∃ a b, r = ⟨some a, some b, true, true⟩ ∧
    vc a b = .eq ∧ normR r = .ver b := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases lo <;> cases hi <;> simp only [normR, true_or]
  rename_i a b
  by_cases h : (il && ih && vc a b == .eq) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, e⟩ := h
    exact .inr ⟨a, b, rfl, e, by simp [e]⟩
  · exact .inl (by simp only [h, Bool.false_eq_true, ite_false])

theorem norm_eq (x r : RM) (c : CM) (hc : buildR x = some c)
    (pf : ∀ a b, x.lo = some a → x.hi = some b → vc a b = .eq → (x.il && x.ih) = true)
    (xc : canonR x = true) :
    ceq c (normR r) = req x r := by
  obtain ⟨mn, mx, imn, imx⟩ := x
  simp only [buildR] at hc
  simp only at pf
  rcases normR_cases r with hn | ⟨a', b', rfl, e', hn⟩ <;> rw [hn]
  · obtain ⟨lo, hi, il, ih⟩ := r
    cases mn <;> cases mx <;> simp only [Option.some.injEq] at hc
    case some.some a b =>
      split at hc
      · rename_i e
        simp only [beq_iff_eq] at e
        have := pf a b rfl rfl e
        simp only [this, ite_true, Option.some.injEq] at hc
        subst hc
        simp only [Bool.and_eq_true] at this
        simp only [ceq, req, this.1, this.2]
        cases lo <;> cases hi <;> simp only [oeq, Bool.false_and, Bool.and_false] <;> try rfl
        rename_i a' b'
        hs_keys [a.key, b.key, a'.key, b'.key]
        revert hn e
        simp only [normR]
        hs_rank_all
        intro hn e
        cases il <;> cases ih <;> (try simp_all) <;> omega
      · cases hc; rfl
    all_goals cases hc
    all_goals first | rfl | (simp_all [canonR]; rfl)
  · cases mn <;> cases mx <;> simp only [Option.some.injEq] at hc
    case some.some a b =>
      split at hc
      · rename_i e
        simp only [beq_iff_eq] at e
        have := pf a b rfl rfl e
        simp only [this, ite_true, Option.some.injEq] at hc
        subst hc
        simp only [Bool.and_eq_true] at this
        simp only [ceq, req, oeq, this.1, this.2]
        hs_keys [a.key, b.key, a'.key, b'.key]
        revert e e'
        hs_rank_all
        intro e e'
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, beq_iff_eq, Int.compare_eq_eq, and_true]
        constructor <;> intro <;> omega
      · cases hc
        rename_i e
        simp only [beq_iff_eq] at e
        simp only [ceq, req, oeq]
        hs_keys [a.key, b.key, a'.key, b'.key]
        revert e e'
        hs_rank_all
        intro e e'
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, beq_iff_eq, Int.compare_eq_eq, Bool.false_eq_true, false_iff, not_and]
        omega
    all_goals cases hc
    all_goals simp [ceq, req, oeq]

theorem sub_hi (l r : RM) (rv : validR r = true) (h : ahigher r l = false) : slower l r = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo' ++ okeys hi')
  revert rv h
  cases hi <;> cases lo' <;> cases hi' <;> cases ih <;> cases il' <;> cases ih' <;>
    (try simp only [validR, ahigher, slower]) <;> hs_rank <;> intro rv h <;> hs_omega

theorem sub_lo (l r : RM) (rv : validR r = true) (h : alower r l = false) : slower r l = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo' ++ okeys hi')
  revert rv h
  cases lo <;> cases lo' <;> cases hi' <;> cases il <;> cases il' <;> cases ih' <;>
    (try simp only [validR, alower, slower]) <;> hs_rank <;> intro rv h <;> hs_omega

theorem oeq_ite (c : Prop) [Decidable c] (x y z : Option VS) :
    oeq (if c then x else y) z = if c then oeq x z else oeq y z := by
  split <;> rfl

theorem beq_ite (c : Prop) [Decidable c] (x y z : Bool) :
    ((if c then x else y) == z) = if c then x == z else y == z := by
  split <;> rfl

theorem low_eq (l r : RM) (lc : canonR l = true) (rc : canonR r = true) :
    (oeq (if alower l r then r.lo else l.lo) r.lo && ((if alower l r then r.il else l.il) == r.il)) =
      !alower r l := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo')
  simp only [oeq_ite, beq_ite]
  revert lc rc
  cases lo <;> cases lo' <;> cases il <;> cases il' <;>
    simp only [canonR, alower] <;> intro lc rc <;> (repeat' split) <;> simp only [oeq] at * <;>
    hs_rank_all <;> hs_omega

theorem high_eq (l r : RM) (lc : canonR l = true) (rc : canonR r = true) :
    (oeq (if ahigher l r then r.hi else l.hi) r.hi && ((if ahigher l r then r.ih else l.ih) == r.ih)) =
      !ahigher r l := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys hi')
  simp only [oeq_ite, beq_ite]
  revert lc rc
  cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    simp only [canonR, ahigher] <;> intro lc rc <;> (repeat' split) <;> simp only [oeq] at * <;>
    hs_rank_all <;> hs_omega

theorem merged_canon (l r : RM) (lc : canonR l = true) (rc : canonR r = true) :
    canonR ⟨if alower l r then r.lo else l.lo, if ahigher l r then r.hi else l.hi,
      if alower l r then r.il else l.il, if ahigher l r then r.ih else l.ih⟩ = true := by
  simp only [canonR, Bool.and_eq_true, Bool.or_eq_true] at lc rc ⊢
  constructor <;> split <;> simp_all

theorem all_model (l r : RM) (lv : validR l = true) (rv : validR r = true) (lc : canonR l = true)
    (rc : canonR r = true) :
    ∃ c, intersectR l r = some c ∧ ceq c (normR r) = (!alower r l && !ahigher r l) := by
  obtain ⟨c, hc, -⟩ := intersect_model l r ((0, 0, 0, .nil) : VS) lv rv
  refine ⟨c, hc, ?_⟩
  unfold intersectR at hc
  by_cases hs : (slower l r || slower r l) = true
  · simp only [hs, ite_true, Option.some.injEq] at hc
    subst hc
    have ne : ceq .empty (normR r) = false := by
      rcases normR_cases r with h | ⟨_, _, _, _, h⟩ <;> rw [h] <;> rfl
    rw [ne]
    cases ha : alower r l <;> cases hh : ahigher r l <;> try rfl
    have := sub_hi l r rv hh
    have := sub_lo l r rv ha
    simp_all
  · simp only [hs, Bool.false_eq_true, ite_false] at hc
    have s1 : slower l r = false := by cases h : slower l r <;> simp_all
    have s2 : slower r l = false := by cases h : slower r l <;> simp_all
    have pf := point_flags l r s1 s2 lv rv
    have hb : buildR ⟨if alower l r then r.lo else l.lo, if ahigher l r then r.hi else l.hi,
        if alower l r then r.il else l.il, if ahigher l r then r.ih else l.ih⟩ = some c := hc
    rw [norm_eq _ r c hb (fun a b ha hb e => pf a b ha hb e) (merged_canon l r lc rc)]
    have lo := low_eq l r lc rc
    have hi := high_eq l r lc rc
    simp only [req]
    rw [← lo, ← hi]
    ac_rfl

open Elixir.HexSolver.Constraints in
theorem allows_all_intersect (left right : Term)
    (requires : «allows_all_intersect:requires/2» left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_intersect:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  simp only [«allows_all_intersect:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, cl⟩, cr⟩ := requires
  obtain ⟨l, hl, lv, lc, -, -⟩ := range_canon hl cl
  obtain ⟨r, hr, rv, rc, rlo, rhi⟩ := range_canon hr cr
  obtain ⟨c, hc, he⟩ := all_model l r lv rv lc rc
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «allows_all_intersect:ensures/2», hl, hr, bind, Except.bind,
    allows_all_code _ _ (ofTable_inner _ n), intersect_code _ _ (ofTable_inner _ n) l r c hc, normalize_code r rc rlo rhi, ceq_code, he, boolT_eq_boolT, beq_self_eq_true]
  rfl

end HexSolverLaws
