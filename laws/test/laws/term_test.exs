defmodule HexSolver.TermLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import HexSolverLaws.Constraints

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 300_000

  alias HexSolver.{Constraint, PackageRange, Term}

  # Lean warnings fail the laws. Lynx sets these options in the translated
  # modules only, so the prelude and postlude files set warningAsError too.
  laws "term", options: [warningAsError: true] do
    # The laws build every version and range from their fields, so string
    # parsing is never reached.
    cutoff &Elixir.Version.Parser.parse_version/1
    cutoff &Elixir.Version.InvalidVersionError.exception/1
    # The constraint functions only enumerate lists.
    cutoff_impls Enumerable, except: [List]
    # Lean can't show that these recursions terminate.
    termination_suffix &:lists.seq_loop/4, ~LEAN"partial_fixpoint"
    termination_suffix &:lists.mergel/2, ~LEAN"partial_fixpoint"
    termination_suffix &:lists.rmergel/2, ~LEAN"partial_fixpoint"
    termination_suffix &HexSolver.Constraint.compare/2, ~LEAN"partial_fixpoint"
    termination_suffix &HexSolver.Constraint.allows_any?/2, ~LEAN"partial_fixpoint"
    termination_suffix &HexSolver.Constraint.do_allows_any?/2, ~LEAN"partial_fixpoint"
    prelude "constraint/prelude"
    postlude ["constraint/postlude", "term/postlude"]

    law inverse_allows(term, outcome),
      requires: (term == :absent or term?(term)) and outcome?(outcome),
      ensures:
        term_allows?(Term.inverse(term(term)), outcome) == not term_allows?(term(term), outcome),
      proof: ~LEAN"""
      exact HexSolverLaws.inverse_allows term outcome requires
      """

    law inverse_twice(term),
      requires: term == :absent or term?(term),
      ensures: Term.inverse(Term.inverse(term(term))) == term(term),
      proof: ~LEAN"""
      exact HexSolverLaws.inverse_twice term requires
      """

    # The intersection of an optional positive term and an optional negative
    # term allows the package to be absent, which the negative term doesn't.
    # The solver doesn't intersect the two: incompatibilities hold no optional
    # positive terms and the partial solution no optional negative ones.
    law intersect_allows(left, right, outcome),
      requires:
        term?(left) and term?(right) and outcome?(outcome) and repo(left) == repo(right) and
          not (optional?(left) and optional?(right) and positive?(left) != positive?(right)),
      ensures:
        term_allows?(Term.intersect(term(left), term(right)), outcome) ==
          (term_allows?(term(left), outcome) and term_allows?(term(right), outcome)),
      proof: ~LEAN"""
      exact HexSolverLaws.intersect_allows left right outcome requires
      """

    # difference/2 gives the package being absent the left term's repo, a
    # negative term that also allows the package from other repos, so it is
    # exact on the outcomes of that repo. It intersects the left term with the
    # inverse of the right one, so the terms intersect_allows excludes are
    # excluded here with the right term inverted.
    law difference_allows(left, right, outcome),
      requires:
        term?(left) and term?(right) and outcome?(outcome) and repo(left) == repo(right) and
          from_repo?(outcome, repo(left)) and
          not (optional?(left) and optional?(right) and positive?(left) == positive?(right)),
      ensures:
        term_allows?(Term.difference(term(left), term(right)), outcome) ==
          (term_allows?(term(left), outcome) and not term_allows?(term(right), outcome)),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_allows left right outcome requires
      """

    law difference_sound(left, right, outcome),
      requires: term?(left) and term?(right) and outcome?(outcome) and repo(left) == repo(right),
      ensures:
        not (term_allows?(term(left), outcome) and not term_allows?(term(right), outcome)) or
          term_allows?(Term.difference(term(left), term(right)), outcome),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_sound left right outcome requires
      """

    # relation/3 calls a negative term and an optional positive term, or two
    # optional positive terms without common versions, :disjoint, although
    # both allow the package to be absent. Incompatibilities, which give it its
    # right term, hold no optional positive terms.
    law relation_subset(left, right, outcome),
      requires:
        term?(left) and term?(right) and outcome?(outcome) and
          not (positive?(right) and optional?(right)),
      ensures:
        not (Term.relation(term(left), term(right), optionals: false) == :subset and
               term_allows?(term(left), outcome)) or term_allows?(term(right), outcome),
      proof: ~LEAN"""
      exact HexSolverLaws.relation_subset left right outcome requires
      """

    law relation_disjoint(left, right, outcome),
      requires:
        term?(left) and term?(right) and outcome?(outcome) and
          not (positive?(right) and optional?(right)),
      ensures:
        not (Term.relation(term(left), term(right), optionals: false) == :disjoint and
               term_allows?(term(left), outcome) and term_allows?(term(right), outcome)),
      proof: ~LEAN"""
      exact HexSolverLaws.relation_disjoint left right outcome requires
      """

    # Unless optionals: false is given, relation/3 calls two optional terms
    # :disjoint, which unit propagation relies on to skip optional dependencies.
    law relation_optionals(left, right),
      requires:
        term?(left) and term?(right) and
          not (optional?(left) and optional?(right)),
      ensures:
        Term.relation(term(left), term(right)) ==
          Term.relation(term(left), term(right), optionals: false),
      proof: ~LEAN"""
      exact HexSolverLaws.relation_optionals left right requires
      """

    # Terms on the same package from different repos can satisfy each other, as a
    # version selected from one repo satisfies a negative term for another repo.
    law satisfies_relation(left, right),
      requires: term?(left) and term?(right),
      ensures:
        Term.satisfies?(term(left), term(right)) ==
          (Term.relation(term(left), term(right)) == :subset),
      proof: ~LEAN"""
      exact HexSolverLaws.satisfies_relation left right requires
      """
  end

  # A term on the package "foo" from a repo, nil or a name, with a constraint
  # constraint?/1 accepts. term(:absent) is the term Term.absent_term/1 builds
  # for the package being absent.
  def term?({repo, constraint, positive, optional}),
    do: repo?(repo) and constraint?(constraint) and is_boolean(positive) and is_boolean(optional)

  def term?(_), do: false

  def term(:absent), do: Term.absent_term(%Term{package_range: %PackageRange{name: "foo"}})

  def term({repo, constraint, positive, optional}),
    do: %Term{
      package_range: %PackageRange{repo: repo, name: "foo", constraint: constraint(constraint)},
      positive: positive,
      optional: optional
    }

  def repo({repo, _constraint, _positive, _optional}), do: repo

  def positive?({_repo, _constraint, positive, _optional}), do: positive

  def optional?({_repo, _constraint, _positive, optional}), do: optional

  # What happens to the package: it's :absent, or {repo, version} when the
  # version is selected from the repo.
  def outcome?(:absent), do: true
  def outcome?({repo, version}), do: repo?(repo) and version?(version)
  def outcome?(_), do: false

  # The outcome is the package being absent or selected from the repo.
  def from_repo?(:absent, _repo), do: true
  def from_repo?({repo, _version}, term_repo), do: repo == term_repo

  # A term allows an outcome. A positive term allows the versions of its
  # constraint from its repo, or from every repo when the repo is :any, and a
  # negative term allows every other outcome. An optional term flips whether
  # the package being absent is allowed: an optional positive term also allows
  # it, and an optional negative term doesn't. nil, which intersect/2 returns
  # for terms without a common outcome, allows none.
  def term_allows?(nil, _outcome), do: false

  def term_allows?(%Term{positive: positive, optional: optional}, :absent),
    do: positive == optional

  def term_allows?(%Term{package_range: range, positive: positive}, {repo, version}),
    do:
      positive ==
        ((range.repo == :any or range.repo == repo) and
           Constraint.allows?(range.constraint, version(version)))

  defp repo?(repo), do: repo == nil or is_binary(repo)
end
