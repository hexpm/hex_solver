defmodule HexSolver.TermTest do
  use HexSolver.Case, async: true

  alias HexSolver.{PackageRange, Term}

  defp term(repo, name, requirement, positive) do
    constraint = HexSolver.Requirement.to_constraint!(requirement)
    package_range = %PackageRange{repo: repo, name: name, constraint: constraint}
    %Term{package_range: package_range, positive: positive}
  end

  describe "satisfies?/2" do
    test "a version from one repo satisfies a negative term for another repo" do
      assert Term.satisfies?(term(nil, "foo", "1.0.0", true), term("a", "foo", "1.0.0", false))
      refute Term.satisfies?(term(nil, "foo", "1.0.0", true), term(nil, "foo", "1.0.0", false))
    end

    test "a term doesn't satisfy a term for another package" do
      refute Term.satisfies?(term(nil, "foo", "1.0.0", true), term(nil, "bar", "1.0.0", false))
    end
  end
end
