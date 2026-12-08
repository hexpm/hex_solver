module

public import Lynx
public import HexSolverLaws.Unite

@[expose] public section

open Lynx

/-!
The constraints `valid?/1` accepts, and the order of ranges that makes the
pieces of a union valid. A union is valid when the maximum of each piece is
below the minimum of the next and some version between them is in neither,
which `apartR` decides from the bounds. A piece within a range keeps apart
from what the range is apart from, which `apart_mono` shows with `hiLE` and
`loGE`, the order of the bounds of ranges.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-- A constraint `valid?/1` accepts: one `constraint?/1` accepts, or the range of
any version. -/
def ValidO (g : GM) : Prop := ValidG g ∨ g = .one .any

/-! ### `valid?/1` -/

theorem valid_range_code (r : RM) : «valid_range?/1» r.term = .ok (boolT (validR r && canonR r)) := by
  have v := valid_code r
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only [«valid_range?/1»]
  hs_maps
  rw [v]
  cases lo <;> cases hi <;> (try simp only [bterm, VS.term]) <;> hs_vers <;>
    cases validR ⟨_, _, il, ih⟩ <;> cases il <;> cases ih <;> rfl

theorem valid_piece_code (c : CM) (h : PieceOK c) : «valid_piece?/1» c.term = .ok Term.true := by
  cases c with
  | ver w => simp [«valid_piece?/1», Term.getMapKeys]
  | range r =>
    obtain ⟨⟨rv, rc, -, -⟩, b⟩ := h
    have v := valid_range_code r
    rw [rv, rc] at v
    obtain ⟨lo, hi, il, ih⟩ := r
    simp only [«valid_piece?/1»]
    hs_maps
    simp only [RM.term] at v
    rw [v]
    cases lo <;> cases hi <;> simp at b <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> rfl
  | empty => exact h.elim
  | any => exact h.elim

theorem valid_pieces_code : ∀ (ps : List CM), ps ≠ [] → (∀ p ∈ ps, PieceOK p) → ChainA ps →
    «valid_pieces?/1» (Term.list (ps.map CM.term)) = .ok Term.true
  | [], h, _, _ => absurd rfl h
  | [p], _, oks, _ => by
    simp only [List.map_cons, List.map_nil, Term.list, «valid_pieces?/1»]
    exact valid_piece_code p (oks p List.mem_cons_self)
  | p :: q :: rest, _, oks, ⟨⟨s, a⟩, chain⟩ => by
    have op := oks p List.mem_cons_self
    have oq := oks q (by simp)
    have tail := valid_pieces_code (q :: rest) (by simp) (fun x hx => oks x (List.mem_cons_of_mem _ hx)) chain
    simp only [List.map_cons] at tail ⊢
    rw [«valid_pieces?/1».eq_def]
    simp only [Term.list] at tail ⊢
    rw [valid_piece_code p op, tail, apart_code p q op oq, s, a]
    rfl

theorem valid_ok (g : GM) (h : ValidO g) : «valid?/1» g.term = .ok Term.true := by
  rcases h with h | rfl
  · cases g with
    | one c =>
      cases c with
      | empty => simp [«valid?/1», Term.getMapKeys]
      | ver w => simp [«valid?/1», Term.getMapKeys]
      | range r =>
        obtain ⟨rv, rc, _, _⟩ := h
        have v := valid_range_code r
        rw [rv, rc] at v
        simpa [«valid?/1», Term.getMapKeys] using v
      | any => exact h.elim
    | union ps =>
      obtain ⟨hl, oks, chain⟩ := h
      match ps, hl, oks, chain with
      | p :: q :: rest, _, oks, chain =>
        have := valid_pieces_code (p :: q :: rest) (by simp) oks chain
        simpa [«valid?/1», Term.getMapKeys] using this
  · simp only [«valid?/1», GM.term, CM.term]
    hs_maps
    simp [«valid_range?/1», Term.getMapKeys, Elixir.HexSolver.Constraints.Range.«valid?/1»,
      Elixir.HexSolver.Constraints.Range.«version_compare/2», nil_ne_nil, Erlang.erlang.«not/1»]

/-! ### The order of bounds -/

/-- The maximum of `p` is below the minimum of `q`, and they don't both include it. -/
def apartR (p q : RM) : Bool :=
  match p.hi, q.lo with
  | some h, some l => match vc h l with
    | .lt => true
    | .eq => !p.ih && !q.il
    | .gt => false
  | _, _ => false

/-- The maximum of `p` is at most that of `q`. -/
def hiLE (p q : RM) : Bool :=
  match p.hi, q.hi with
  | _, none => true
  | none, some _ => false
  | some a, some b => match vc a b with
    | .lt => true
    | .eq => !p.ih || q.ih
    | .gt => false

/-- The minimum of `p` is at least that of `q`. -/
def loGE (p q : RM) : Bool :=
  match p.lo, q.lo with
  | _, none => true
  | none, some _ => false
  | some a, some b => match vc a b with
    | .gt => true
    | .eq => !p.il || q.il
    | .lt => false

theorem apart_mono (a b p c : RM) (h : apartR a b = true) (hp : hiLE p a = true) (hc : loGE c b = true) :
    apartR p c = true := by
  obtain ⟨_x0, ah, _x2, aih⟩ := a
  obtain ⟨bl, _x1, bil, _x3⟩ := b
  obtain ⟨_x0, ph, _x2, pih⟩ := p
  obtain ⟨cl, _x1, cil, _x3⟩ := c
  hs_keys (okeys ah ++ okeys bl ++ okeys ph ++ okeys cl)
  revert h hp hc
  cases ah <;> cases bl <;> cases ph <;> cases cl <;> cases aih <;> cases bil <;> cases pih <;> cases cil <;>
    (try simp only [apartR, hiLE, loGE]) <;> hs_rank <;> intro h hp hc <;> hs_omega

theorem hiLE_refl (p : RM) : hiLE p p = true := by
  obtain ⟨_x0, hi, _x2, ih⟩ := p
  cases hi <;> simp [hiLE, vc_refl]

theorem loGE_refl (p : RM) : loGE p p = true := by
  obtain ⟨lo, _x1, il, _x3⟩ := p
  cases lo <;> simp [loGE, vc_refl]

theorem loGE_trans (a b c : RM) (h1 : loGE a b = true) (h2 : loGE b c = true) : loGE a c = true := by
  obtain ⟨al, _x1, ail, _x3⟩ := a
  obtain ⟨bl, _x1, bil, _x3⟩ := b
  obtain ⟨cl, _x1, cil, _x3⟩ := c
  hs_keys (okeys al ++ okeys bl ++ okeys cl)
  revert h1 h2
  cases al <;> cases bl <;> cases cl <;> cases ail <;> cases bil <;> cases cil <;>
    (try simp only [loGE]) <;> hs_rank <;> intro h1 h2 <;> hs_omega

/-- A range apart below a valid range is no higher than its minimum. -/
theorem apart_loGE (a b : RM) (av : validR a = true) (h : apartR a b = true) : loGE b a = true := by
  obtain ⟨al, ah, ail, aih⟩ := a
  obtain ⟨bl, _x1, bil, _x3⟩ := b
  hs_keys (okeys al ++ okeys ah ++ okeys bl)
  revert av h
  cases al <;> cases ah <;> cases bl <;> cases ail <;> cases aih <;> cases bil <;>
    (try simp only [validR, apartR, loGE]) <;> hs_rank <;> intro av h <;> hs_omega

/-- `Apart` on two pieces compares their ranges. -/
theorem apart_piece (p q : CM) (hp : isPiece p = true) (hq : isPiece q = true) :
    (slowerC p q && !adjR (toR p) (toR q)) = apartR (toR p) (toR q) := by
  cases p <;> simp [isPiece] at hp <;> cases q <;> simp [isPiece] at hq
  · rename_i a b
    hs_keys [a.key, b.key]
    simp only [slowerC, adjR, toR, pointR, apartR, oeqB]
    hs_rank
    hs_omega
  · rename_i a r
    obtain ⟨lo, hi, il, ih⟩ := r
    hs_keys (okeys lo ++ [a.key])
    cases lo <;> cases il <;> simp only [slowerC, adjR, toR, pointR, apartR, oeqB] <;> hs_rank <;> hs_omega
  · rename_i r b
    obtain ⟨lo, hi, il, ih⟩ := r
    hs_keys (okeys hi ++ [b.key])
    cases hi <;> cases ih <;> simp only [slowerC, adjR, toR, pointR, apartR, oeqB] <;> hs_rank <;> hs_omega
  · rename_i l r
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    hs_keys (okeys hi ++ okeys lo')
    cases hi <;> cases lo' <;> cases ih <;> cases il' <;> simp only [slowerC, slower, adjR, toR, apartR, oeqB] <;>
      hs_rank <;> hs_omega

theorem apartR_normC_left (p : CM) (q : RM) : apartR (toR (normC p)) q = apartR (toR p) q := by
  cases p with
  | range r =>
    rcases normR_cases r with h | ⟨a, b, rfl, -, h⟩
    · simp only [normC, h]
    · simp only [normC, h]
      rfl
  | _ => rfl

theorem apartR_normC_right (p : RM) (q : CM) : apartR p (toR (normC q)) = apartR p (toR q) := by
  cases q with
  | range r =>
    rcases normR_cases r with h | ⟨a, b, rfl, e, h⟩
    · simp only [normC, h]
    · simp only [normC, h, toR, pointR]
      obtain ⟨_x0, hi, _x2, ih⟩ := p
      cases hi with
      | none => rfl
      | some x =>
        hs_keys [x.key, a.key, b.key]
        revert e
        simp only [apartR]
        hs_rank
        intro e
        hs_omega
  | _ => rfl

/-! ### Ordered pieces -/

/-- Each range is apart from the next. -/
def ChainR : List RM → Prop
  | r :: s :: rest => apartR r s = true ∧ ChainR (s :: rest)
  | _ => True

theorem chainR_tail {r : RM} {rest : List RM} (h : ChainR (r :: rest)) : ChainR rest := by
  cases rest with
  | nil => trivial
  | cons => exact h.2

theorem chainR_append : ∀ (a b : List RM), ChainR a → ChainR b →
    (∀ x ∈ a.getLast?, ∀ y ∈ b.head?, apartR x y = true) → ChainR (a ++ b)
  | [], _, _, hb, _ => hb
  | [x], [], _, _, _ => trivial
  | [x], y :: b, _, hb, h => ⟨h x rfl y rfl, hb⟩
  | x :: y :: a, b, ⟨hxy, ha⟩, hb, h => ⟨hxy, chainR_append (y :: a) b ha hb (fun u hu v hv => h u (by
      simpa [List.getLast?_cons_cons] using hu) v hv)⟩

/-- The pieces of a union, as `ChainA` orders them. -/
theorem chainA_chainR : ∀ (ps : List CM), (∀ p ∈ ps, PieceOK p) → ChainA ps → ChainR (ps.map toR)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | p :: q :: rest, oks, ⟨⟨s, a⟩, chain⟩ => by
    refine ⟨?_, chainA_chainR (q :: rest) (fun x hx => oks x (List.mem_cons_of_mem _ hx)) chain⟩
    rw [← apart_piece p q (pieceOK_isPiece (oks p List.mem_cons_self)) (pieceOK_isPiece (oks q (by simp))), s, a]
    rfl

theorem chainR_chainA : ∀ (ps : List CM), (∀ p ∈ ps, isPiece p = true) → ChainR (ps.map toR) → ChainA ps
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | p :: q :: rest, hs, ⟨a, chain⟩ => by
    refine ⟨?_, chainR_chainA (q :: rest) (fun x hx => hs x (List.mem_cons_of_mem _ hx)) chain⟩
    have := apart_piece p q (hs p List.mem_cons_self) (hs q (by simp))
    rw [a] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this

/-- A piece of a union of a constraint: normalizable, with a valid range. -/
def OutP (c : CM) : Prop := AccOK c ∧ validR (toR c) = true

theorem apart_hi {p q : RM} (h : apartR p q = true) : p.hi.isSome = true := by
  obtain ⟨_x0, hi, _x2, _x3⟩ := p
  obtain ⟨lo, _x1, _x2, _x3⟩ := q
  cases hi <;> cases lo <;> simp_all [apartR]

theorem apart_lo {p q : RM} (h : apartR p q = true) : q.lo.isSome = true := by
  obtain ⟨_x0, hi, _x2, _x3⟩ := p
  obtain ⟨lo, _x1, _x2, _x3⟩ := q
  cases hi <;> cases lo <;> simp_all [apartR]

/-- The pieces of an ordered list of at least two pieces each have a bound. -/
theorem chain_bounded : ∀ (cs : List CM), 2 ≤ cs.length → ChainR (cs.map toR) →
    ∀ c ∈ cs, ((toR c).lo.isSome || (toR c).hi.isSome) = true
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | p :: q :: rest, _, ⟨a, chain⟩ => by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [apart_hi a]
    · rcases List.mem_cons.mp hc with rfl | hc
      · simp [apart_lo a]
      · exact chain_bounded (q :: rest) (by simp; exact List.length_pos_of_mem hc) chain c (List.mem_cons_of_mem _ hc)

theorem normC_piece (c : CM) (ok : OutP c) (b : ((toR c).lo.isSome || (toR c).hi.isSome) = true) :
    PieceOK (normC c) := by
  obtain ⟨a, v⟩ := ok
  cases c with
  | ver w => exact a
  | range r =>
    obtain ⟨rc, rlo, rhi⟩ := a
    rcases normR_cases r with h | ⟨x, y, rfl, -, h⟩
    · simp only [normC, h]
      exact ⟨⟨v, rc, rlo, rhi⟩, b⟩
    · simp only [normC, h]
      exact rhi
  | empty => exact a.elim
  | any => simp [toR, RM.unbounded] at b

theorem normC_isPiece (c : CM) (h : isPiece c = true) : isPiece (normC c) = true := by
  cases c with
  | range r => rcases normR_cases r with e | ⟨x, y, rfl, -, e⟩ <;> simp only [normC, e] <;> rfl
  | _ => exact h

theorem chain_normC : ∀ (cs : List CM), (∀ c ∈ cs, isPiece c = true) → ChainR (cs.map toR) →
    ChainR ((cs.map normC).map toR)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | p :: q :: rest, hs, ⟨a, chain⟩ => by
    refine ⟨?_, chain_normC (q :: rest) (fun x hx => hs x (List.mem_cons_of_mem _ hx)) chain⟩
    rw [apartR_normC_left, apartR_normC_right]
    exact a

theorem chain_isPiece : ∀ (cs : List CM), 2 ≤ cs.length → (∀ c ∈ cs, OutP c) → ChainR (cs.map toR) →
    ∀ c ∈ cs, isPiece c = true := by
  intro cs hl ok chain c hc
  have b := chain_bounded cs hl chain c hc
  cases c with
  | ver _ => rfl
  | range _ => rfl
  | empty => exact (ok _ hc).1.elim
  | any => simp [toR, RM.unbounded] at b

/-- `from_list/1` on ordered pieces makes a valid constraint. -/
theorem fromL_valid (cs : List CM) (ok : ∀ c ∈ cs, OutP c) (chain : ChainR (cs.map toR)) : ValidO (fromL cs) := by
  match cs, ok, chain with
  | [], _, _ => exact .inl trivial
  | [c], ok, _ =>
    have oc := ok c List.mem_cons_self
    cases c with
    | ver w => exact .inl oc.1
    | range r =>
      obtain ⟨⟨rc, rlo, rhi⟩, v⟩ := oc
      rcases normR_cases r with h | ⟨x, y, rfl, -, h⟩
      · exact .inl (by simp only [fromL, normC, h]; exact ⟨v, rc, rlo, rhi⟩)
      · exact .inl (by simp only [fromL, normC, h]; exact rhi)
    | empty => exact oc.1.elim
    | any => exact .inr rfl
  | a :: b :: rest, ok, chain =>
    have hl : 2 ≤ (a :: b :: rest).length := by simp
    have pieces := chain_isPiece _ hl ok chain
    refine .inl ⟨by simp, fun p hp => ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      exact normC_piece c (ok c hc) (chain_bounded _ hl chain c hc)
    · apply chainR_chainA
      · intro p hp
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
        exact normC_isPiece c (pieces c hc)
      · exact chain_normC _ pieces chain

end HexSolverLaws
