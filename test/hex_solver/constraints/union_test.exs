defmodule HexSolver.Constraints.UnionTest do
  use HexSolver.Case, async: true
  use ExUnitProperties

  alias HexSolver.{Constraint, Requirement, Util}
  alias HexSolver.Constraints.Union

  property "allows?/2" do
    check all union <- union(),
              version <- version() do
      assert Enum.any?(union.ranges, &Constraint.allows_any?(&1, version)) ==
               Constraint.allows?(union, version)
    end
  end

  property "allows_any?/2" do
    check all union <- union(),
              constraint <- constraint() do
      assert Enum.any?(union.ranges, &Constraint.allows_any?(&1, constraint)) ==
               Constraint.allows_any?(union, constraint)
    end
  end

  property "allows_all?/2" do
    check all union <- union(),
              constraint <- constraint() do
      if Enum.all?(union.ranges, &Constraint.allows_all?(&1, constraint)) do
        assert Constraint.allows_all?(union, constraint)
      end
    end
  end

  describe "difference/2" do
    property "with contained versions" do
      check all versions <- uniq_list_of(version(), min_length: 2, max_length: 10) do
        versions = Enum.sort(versions, Util.compare(HexSolver.Constraint))
        version = Enum.random(versions)
        difference = Constraint.difference(%Union{ranges: versions}, version)

        if length(versions) == 2 do
          assert %Version{} = difference
          assert versions -- [version] == [difference]
        else
          refute version in difference.ranges
          assert length(difference.ranges) == length(versions) - 1
        end
      end
    end

    property "with not contained versions" do
      check all versions <- uniq_list_of(version(), min_length: 2, max_length: 10),
                version <- version(),
                version not in versions do
        versions = Enum.sort(versions, Util.compare(HexSolver.Constraint))
        union = %Union{ranges: versions}
        assert Constraint.difference(union, version) == union
      end
    end

    test "with a version split off the end of a range" do
      left = Requirement.to_constraint!("<= 2.0.0 or == 3.0.0")
      right = Requirement.to_constraint!("> 1.0.0 and < 2.0.0 or > 2.0.0 and < 2.5.0")

      assert Constraint.difference(left, right) ==
               Requirement.to_constraint!("<= 1.0.0 or == 2.0.0 or == 3.0.0")
    end
  end

  property "to_string/1" do
    check all union <- union() do
      assert is_binary(Constraint.to_string(union))
    end
  end

  test "to_requirement/1" do
    union = %Union{ranges: [v("1.0.0"), %HexSolver.Constraints.Range{min: v("2.0.0")}]}

    assert Constraint.to_requirement(union) == "1.0.0 or > 2.0.0"
  end

  property "Kernel.inspect/1" do
    check all union <- union() do
      assert is_binary(inspect(union))
    end
  end
end
