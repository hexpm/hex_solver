module

public import Lynx
public import HexSolverLaws.Difference
public import HexSolverLaws.Compare

@[expose] public section

open Lynx

/-!
A model of the constraints `constraint?/1` accepts, built by `constraint/1`:
one `Empty`, `Version` or `Range` struct, or a union of pieces as `GM.union`.
`Constraint.allows?/2` on a union of any number of pieces calls itself on each
piece through `Enum.any?/2`, which takes one level of call depth.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-! ### The constraints `constraint?/1` accepts -/

/-- The range a piece stands for, as `to_range/1` builds it. -/
def toR : CM → RM
  | .ver v => pointR v
  | .range r => r
  | .empty => RM.unbounded
  | .any => RM.unbounded

/-- A range in the canonical form of `normalize/1` whose bounds are valid versions. -/
def goodR (r : RM) : Prop := CanonR r ∧ r.ok

theorem goodR.valid {r : RM} (h : goodR r) : validR r = true := by
  obtain ⟨v, -, -, -, -, av, -⟩ := two_of_canon r h.1 h.2
  exact valid_of_allows r v av

theorem goodR.canon {r : RM} (h : goodR r) : canonR r = true := canonR_of r h.1

/-- A piece of a union as `piece?/1` accepts it. -/
def PieceOK : CM → Prop
  | .ver v => VOK v
  | .range r => goodR r ∧ (r.lo.isSome || r.hi.isSome) = true
  | _ => False

/-- `adjacent?/2` on two ranges. -/
def adjR (l r : RM) : Bool := (oeqB l.hi r.lo && ((l.ih && !r.il) || (!l.ih && r.il))) || succE l r

/-- Consecutive pieces of a union. -/
def Apart (p q : CM) : Prop := slowerC p q = true ∧ adjR (toR p) (toR q) = false

def ChainA : List CM → Prop
  | p :: q :: rest => Apart p q ∧ ChainA (q :: rest)
  | _ => True

def UnionOK (ps : List CM) : Prop := 2 ≤ ps.length ∧ (∀ p ∈ ps, PieceOK p) ∧ ChainA ps

/-- A constraint: one struct, or a union of pieces. -/
inductive GM where
  | one (c : CM)
  | union (ps : List CM)

@[reducible] def GM.term : GM → Term
  | .one c => c.term
  | .union ps => unionL ps

def ValidG : GM → Prop
  | .one .empty => True
  | .one (.ver v) => VOK v
  | .one (.range r) => goodR r
  | .one .any => False
  | .union ps => UnionOK ps

theorem bterm_eq_code (a b : Option VS) :
    Erlang.erlang.«==/2» (bterm a) (bterm b) = .ok (boolT (oeqB a b)) := by
  cases a <;> cases b
  · exact nil_eq_nil
  · rename_i b; obtain ⟨b1, b2, b3, b4⟩ := b; exact nil_eq_ver b1 b2 b3 b4
  · rename_i a; obtain ⟨a1, a2, a3, a4⟩ := a; exact ver_eq_nil a1 a2 a3 a4
  · rename_i a b
    obtain ⟨a1, a2, a3, a4⟩ := a
    obtain ⟨b1, b2, b3, b4⟩ := b
    rw [bterm, bterm, VS.term, VS.term, version_eq]
    simp only [oeqB, vc, VS.key]
    by_cases e : tcmp (key a1 a2 a3 a4) (key b1 b2 b3 b4) = .eq
    · simp [e]
    · have f : (tcmp (key a1 a2 a3 a4) (key b1 b2 b3 b4) == .eq) = false := by simpa using e
      simp [e, f]

open Elixir.HexSolver in
theorem to_range_code (c : CM) (h : PieceOK c) : Constraint.«to_range/1» c.term = .ok (toR c).term := by
  cases c with
  | ver v => simp [Constraint.«to_range/1», toR, pointR, Term.getMapKeys]
  | range r => simp [Constraint.«to_range/1», toR, Term.getMapKeys]
  | empty => exact h.elim
  | any => exact h.elim

open Elixir.HexSolver in
theorem to_range_rm (r : RM) : Constraint.«to_range/1» r.term = .ok r.term := by
  simp [Constraint.«to_range/1», Term.getMapKeys]

open Elixir.HexSolver in
theorem adjacent_code (D : Dispatcher) (l r : RM) (hr : r.ok) :
    Constraint.«adjacent?/2» D l.term r.term = .ok (boolT (adjR l r)) := by
  simp only [Constraint.«adjacent?/2», to_range_rm, bind, Except.bind, pure, Except.pure]
  simp only [successor_edges_code D l r hr, adjR]
  generalize succE l r = s
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_maps
  simp only [bterm_eq_code]
  cases oeqB hi lo' <;> cases il <;> cases ih <;> cases il' <;> cases ih' <;> cases s <;>
    simp [Erlang.erlang.«not/1»]

theorem bterm_inj {a b : Option VS} (h : bterm a = bterm b) : a = b := by
  cases a <;> cases b <;> simp [bterm, VS.term] at h ⊢
  rename_i a b
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp_all

theorem boolT_inj {a b : Bool} (h : boolT a = boolT b) : a = b := by
  cases a <;> cases b <;> simp_all

theorem rm_term_inj {r s : RM} (h : r.term = s.term) : r = s := by
  obtain ⟨lo, hi, il, ih, a1⟩ := r
  obtain ⟨lo', hi', il', ih', a2⟩ := s
  cases a1 <;> cases a2 <;>
    simp only [RM.term, RM.entries, RM.stdEntries, Bool.false_eq_true, ↓reduceIte, Term.map.injEq, List.cons.injEq,
      Prod.mk.injEq, true_and, and_true, Term.atom.injEq, String.reduceEq, false_and, and_false] at h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    rw [bterm_inj h1, bterm_inj h2, boolT_inj h3, boolT_inj h4]
  · obtain ⟨h3, h1, h2, h4⟩ := h
    rw [bterm_inj h1, bterm_inj h2, boolT_inj h3, boolT_inj h4]

theorem range_good {D : Dispatcher} {r : Term} (h : «range?/1» r = .ok Term.true)
    (hc : «canonical?/1» D r = .ok Term.true) :
    ∃ mn mx im iM l, r = .tuple #[mn, mx, im, iM] ∧ «range/1» r = .ok (RM.term l) ∧ goodR l ∧
      (l.lo = none → mn = .atom "nil") ∧ (l.hi = none → mx = .atom "nil") := by
  obtain ⟨mn, mx, im, iM, rfl, hn, hx, hi, hI, hv⟩ := range_spec h
  obtain ⟨lo, hlo, plo, nlo⟩ := bound_opt hn
  obtain ⟨hi', hhi, phi, nhi⟩ := bound_opt hx
  obtain ⟨il, rfl⟩ := bool_opt hi
  obtain ⟨ih, rfl⟩ := bool_opt hI
  have built : «range/1» (.tuple #[mn, mx, boolT il, boolT ih]) = .ok (RM.term ⟨lo, hi', il, ih, false⟩) := by
    simp only [«range/1», hlo, hhi]
    rfl
  obtain ⟨l, hl, -, lk, la, lc⟩ := range_canon h hc
  rw [built] at hl
  have e : RM.term ⟨lo, hi', il, ih, false⟩ = l.term := by simpa using hl
  cases rm_term_inj e
  exact ⟨mn, mx, boolT il, boolT ih, _, rfl, built, ⟨lc, lk⟩, nlo, nhi⟩

theorem piece_spec {D : Dispatcher} {t : Term} (h : «piece?/1» D t = .ok Term.true) :
    ∃ c, «constraint/1» t = .ok c.term ∧ PieceOK c := by
  rw [«piece?/1».eq_def] at h
  split at h
  · rename_i v
    obtain ⟨w, rfl, hw⟩ := version_ok h
    exact ⟨.ver w, rfl, hw⟩
  · rename_i r mn mx _ _
    simp only [Term.«true», Except.andAlso_eq_true, Except.orElse_eq_true] at h
    obtain ⟨⟨hr, hc⟩, hn⟩ := h
    obtain ⟨mn', mx', im, iM, l, e, built, good, nlo, nhi⟩ := range_good hr hc
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
    obtain ⟨rfl, rfl, -, -⟩ := e
    refine ⟨.range l, by simpa [«constraint/1»] using built, good, ?_⟩
    simp only [Bool.or_eq_true]
    rcases hn with hn | hn
    · left
      cases e : l.lo
      · rw [nlo e] at hn; simp [nil_ne_nil] at hn
      · rfl
    · right
      cases e : l.hi
      · rw [nhi e] at hn; simp [nil_ne_nil] at hn
      · rfl
  · simp at h

theorem piece_shape {c : CM} (h : PieceOK c) : (∃ x, c = .ver x) ∨ (∃ r, c = .range r) := by
  cases c with
  | ver x => exact .inl ⟨x, rfl⟩
  | range r => exact .inr ⟨r, rfl⟩
  | empty => exact h.elim
  | any => exact h.elim

theorem toR_ok (c : CM) (h : PieceOK c) : (toR c).ok := by
  cases c with
  | ver v => exact ⟨h, h⟩
  | range r => exact h.1.2
  | _ => exact h.elim

open Elixir.HexSolver in
theorem adjacent_piece_code (D : Dispatcher) (c d : CM) (hc : PieceOK c) (hd : PieceOK d) :
    Constraint.«adjacent?/2» D c.term d.term = .ok (boolT (adjR (toR c) (toR d))) := by
  rw [← adjacent_code D _ _ (toR_ok d hd)]
  simp only [Constraint.«adjacent?/2», to_range_code c hc, to_range_code d hd, to_range_rm]

theorem apart_code (D : Dispatcher) (c d : CM) (hc : PieceOK c) (hd : PieceOK d) :
    «apart?/2» D c.term d.term = .ok (boolT (slowerC c d && !adjR (toR c) (toR d))) := by
  simp only [«apart?/2», slowerC_code c d (piece_shape hc) (piece_shape hd), adjacent_piece_code D c d hc hd,
    bind, Except.bind, not_boolT, andAlso_ok_boolT]

theorem constraints_cons (h t : Term) :
    «constraints/1» (.cons h t) = (do let a ← «constraint/1» h; let b ← «constraints/1» t; pure (.cons a b)) := by
  rw [«constraints/1».eq_def]

theorem pieces_spec {D : Dispatcher} : ∀ {t : Term}, «pieces?/1» D t = .ok Term.true →
    ∃ p ps h rest, t = .cons h rest ∧ «constraint/1» h = .ok p.term ∧
      «constraints/1» t = .ok (Term.list ((p :: ps).map CM.term)) ∧ (∀ x ∈ p :: ps, PieceOK x) ∧ ChainA (p :: ps) := by
  intro t ht
  induction t using «pieces?/1».induct with
  | case1 piece =>
    rw [«pieces?/1».eq_def] at ht
    obtain ⟨c, hc, ok⟩ := piece_spec ht
    refine ⟨c, [], piece, .nil, rfl, hc, ?_, by simpa using ok, trivial⟩
    simp [hc, «constraints/1»]
  | case2 piece next rest' ih =>
    rw [«pieces?/1».eq_def] at ht
    simp only [Term.«true», Except.andAlso_eq_true] at ht
    obtain ⟨⟨hp, hr⟩, ha⟩ := ht
    obtain ⟨q, qs, h', r', e, hq, hqs, oks, chain⟩ := ih hr
    simp only [Term.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨c, hc, okc⟩ := piece_spec hp
    have okq : PieceOK q := oks q List.mem_cons_self
    simp only [hc, hq, bind, Except.bind, apart_code D c q okc okq, Except.ok.injEq, boolT_true_iff,
      Bool.and_eq_true, Bool.not_eq_true'] at ha
    refine ⟨c, q :: qs, piece, _, rfl, hc, ?_, ?_, ⟨ha.1, ha.2⟩, chain⟩
    · rw [constraints_cons, hc]
      simp only [bind, Except.bind]
      rw [hqs]
      rfl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact okc
      · exact oks x hx
  | case3 t n1 n2 =>
    rw [«pieces?/1».eq_def] at ht
    split at ht
    · exact absurd rfl (n1 _)
    · exact absurd rfl (n2 _ _ _)
    · simp at ht

def allowsG : GM → VS → Bool
  | .one c, v => allowsC c v
  | .union ps, v => anyC ps v

open Elixir.HexSolver in
theorem allowsG_code (n : Nat) (g : GM) (v : VS) :
    Constraint.«allows?/2» (DT (n + 1)) g.term v.term = .ok (boolT (allowsG g v)) := by
  cases g with
  | one c => exact constraint_allows_code _ c v
  | union ps => exact allows_unionL n ps v

theorem some_allows_code (D : Dispatcher) (v : VS) :
    ∀ (ps : List CM) (t : Term), «constraints/1» t = .ok (Term.list (ps.map CM.term)) →
      «some_allows?/2» D t v.term = .ok (boolT (anyC ps v))
  | [], t, h => by
    match t with
    | .nil => rfl
    | .cons a rest =>
      rw [constraints_cons] at h
      cases h1 : «constraint/1» a <;> cases h2 : «constraints/1» rest <;> simp [h1, h2, bind, Except.bind] at h
    | .integer _ | .float _ | .atom _ | .reference _ | .function _ _ _ _ _ | .pid _ | .tuple _ | .map _
    | .bitstring _ _ _ => simp [«constraints/1»] at h
  | p :: ps, t, h => by
    match t with
    | .nil => simp [«constraints/1»] at h
    | .cons a rest =>
      rw [constraints_cons] at h
      cases h1 : «constraint/1» a <;> cases h2 : «constraints/1» rest <;> simp [h1, h2, bind, Except.bind] at h
      obtain ⟨rfl, e⟩ := h
      rw [«some_allows?/2».eq_def]
      simp only [h1, bind, Except.bind, constraint_allows_code, some_allows_code D v ps rest (by rw [h2, e])]
      simp [anyC, orElse_ok_boolT]
    | .integer _ | .float _ | .atom _ | .reference _ | .function _ _ _ _ _ | .pid _ | .tuple _ | .map _
    | .bitstring _ _ _ => simp [«constraints/1»] at h

theorem union_spec {D : Dispatcher} {t : Term} (h : «constraint?/1» D (.tuple #[.atom "union", t]) = .ok Term.true) :
    ∃ ps, «constraint/1» (.tuple #[.atom "union", t]) = .ok (unionL ps) ∧
      «constraints/1» t = .ok (Term.list (ps.map CM.term)) ∧ UnionOK ps := by
  rw [«constraint?/1».eq_def] at h
  split at h
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rename_i ps a b rest heq
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, true_and, and_true] at heq
    subst heq
    obtain ⟨p, qs, h', r', e, -, hps, oks, chain⟩ := pieces_spec h
    refine ⟨p :: qs, ?_, hps, ?_, oks, chain⟩
    · rw [«constraint/1».eq_def]
      simp only
      rw [hps]
      rfl
    · simp only [Term.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      cases qs with
      | nil =>
        have := hps
        rw [constraints_cons, constraints_cons] at this
        cases h1 : «constraint/1» a <;> cases h2 : «constraint/1» b <;> cases h3 : «constraints/1» rest <;>
          simp [h1, h2, h3, bind, Except.bind] at this
      | cons => simp
  · simp at h

theorem union_pieces_allows (pieces version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_pieces_allows:requires/2» Erlang.program.fun_table depth pieces version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_pieces_allows:ensures/2» Erlang.program.fun_table depth pieces version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_pieces_allows:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hu, hv⟩ := requires
  obtain ⟨ps, hc, hps, -⟩ := union_spec hu
  obtain ⟨w, hw, -⟩ := version_vs hv
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «union_pieces_allows:ensures/2», hc, hw, bind, Except.bind, allows_unionL,
    some_allows_code _ w ps pieces hps, boolT_eq_boolT, beq_self_eq_true]
  rfl

theorem constraint_spec {D : Dispatcher} {t : Term} (h : «constraint?/1» D t = .ok Term.true) :
    ∃ g, «constraint/1» t = .ok g.term ∧ ValidG g := by
  have h0 := h
  rw [«constraint?/1».eq_def] at h
  split at h
  · exact ⟨.one .empty, rfl, trivial⟩
  · obtain ⟨w, rfl, hw⟩ := version_ok h
    exact ⟨.one (.ver w), rfl, hw⟩
  · simp only [Term.«true», Except.andAlso_eq_true] at h
    obtain ⟨mn, mx, im, iM, l, -, built, good, -, -⟩ := range_good h.1 h.2
    exact ⟨.one (.range l), by simpa [«constraint/1»] using built, good⟩
  · obtain ⟨ps, hc, -, ok⟩ := union_spec h0
    exact ⟨.union ps, hc, ok⟩
  · simp at h

end HexSolverLaws
