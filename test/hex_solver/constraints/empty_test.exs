defmodule HexSolver.Constraints.EmptyTest do
  use HexSolver.Case, async: true
  use ExUnitProperties

  alias HexSolver.Constraint
  alias HexSolver.Constraints.Empty

  test "any?/1" do
    refute Constraint.any?(%Empty{})
  end

  test "empty?/1" do
    assert Constraint.empty?(%Empty{})
  end

  test "to_string/1" do
    assert Constraint.to_string(%Empty{}) == "empty"
  end

  test "to_requirement/1" do
    assert Constraint.to_requirement(%Empty{}) == "< 0.0.0-0"
  end

  test "Kernel.inspect/1" do
    assert inspect(%Empty{}) == "#Empty<>"
  end

  property "allows?/2" do
    check all version <- version() do
      refute Constraint.allows?(%Empty{}, version)
    end
  end

  property "allows_any?/2" do
    check all constraint <- constraint() do
      assert Constraint.allows_any?(%Empty{}, constraint) == Constraint.empty?(constraint)
    end
  end

  property "allows_all?/2" do
    check all constraint <- constraint() do
      assert Constraint.allows_all?(%Empty{}, constraint) == Constraint.empty?(constraint)
    end
  end

  property "difference/2" do
    check all constraint <- constraint() do
      assert Constraint.difference(%Empty{}, constraint) == %Empty{}
    end
  end

  property "intersect/2" do
    check all constraint <- constraint() do
      assert Constraint.intersect(%Empty{}, constraint) == %Empty{}
    end
  end

  property "union/2" do
    check all constraint <- constraint() do
      assert Constraint.union(%Empty{}, constraint) == constraint
    end
  end

  property "compare/2" do
    check all constraint <- constraint(),
              max_runs: 10 do
      assert_raise FunctionClauseError, fn ->
        Constraint.compare(%Empty{}, constraint)
      end
    end
  end
end
