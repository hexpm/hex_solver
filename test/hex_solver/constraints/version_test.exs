defmodule HexSolver.Constraints.VersionTest do
  use HexSolver.Case, async: true
  use ExUnitProperties

  alias HexSolver.{Constraint, Util}
  alias HexSolver.Constraints.{Empty, Range, Union}

  property "any?/1" do
    check all version <- version() do
      refute Constraint.any?(version)
    end
  end

  property "empty?/1" do
    check all version <- version() do
      refute Constraint.empty?(version)
    end
  end

  property "allows?/2" do
    check all version1 <- version(),
              version2 <- version() do
      assert Constraint.allows?(version1, version2) == (version1 == version2)
    end
  end

  property "allows_any?/2 with empty" do
    check all version <- version() do
      refute Constraint.allows_any?(version, %Empty{})
    end
  end

  property "allows_any?/2" do
    check all version <- version(),
              constraint <- constraint() do
      Constraint.allows_any?(version, constraint) == Constraint.allows?(constraint, version)
    end
  end

  describe "allows_all?/2" do
    property "with empty" do
      check all version <- version() do
        assert Constraint.allows_all?(version, %Empty{})
      end
    end

    property "with version" do
      check all version1 <- version(),
                version2 <- version() do
        assert Constraint.allows_all?(version1, version2) == (version1 == version2)
      end
    end

    property "with range" do
      check all version <- version() do
        range = %Range{min: version, max: version, include_min: true, include_max: true}
        assert Constraint.allows_all?(version, range)
      end

      check all version <- version(),
                range <- range(),
                Constraint.to_range(version) != range do
        refute Constraint.allows_all?(version, range)
      end
    end

    property "with union" do
      check all version <- version(),
                union <- union() do
        assert Constraint.allows_all?(version, union) ==
                 Enum.all?(union.ranges, &Constraint.allows_all?(version, &1))
      end
    end
  end

  property "compare/2" do
    check all version1 <- version(),
              version2 <- version() do
      assert Constraint.compare(version1, version2) == Elixir.Version.compare(version1, version2)
    end
  end

  property "difference/2 intersect/2 opposites" do
    check all version <- version(),
              constraint <- constraint() do
      assert Constraint.difference(version, constraint) in [%Empty{}, version]
      assert Constraint.intersect(version, constraint) in [%Empty{}, version]

      assert Constraint.difference(version, constraint) !=
               Constraint.intersect(version, constraint)
    end
  end

  test "difference/2" do
    assert Constraint.difference(v("1.0.0"), v("2.0.0")) == v("1.0.0")
    assert Constraint.difference(v("1.0.0"), %Empty{}) == v("1.0.0")
    assert Constraint.difference(v("2.0.0"), %Range{min: v("1.0.0"), max: v("3.0.0")}) == %Empty{}

    assert Constraint.difference(v("4.0.0"), %Range{min: v("1.0.0"), max: v("3.0.0")}) ==
             v("4.0.0")

    assert Constraint.difference(v("1.0.0"), %Union{ranges: [v("1.0.0"), v("2.0.0")]}) == %Empty{}

    assert Constraint.difference(v("3.0.0"), %Union{ranges: [v("1.0.0"), v("2.0.0")]}) ==
             v("3.0.0")
  end

  test "intersect/2" do
    assert Constraint.intersect(v("1.0.0"), v("2.0.0")) == %Empty{}
    assert Constraint.intersect(v("1.0.0"), %Empty{}) == %Empty{}

    assert Constraint.intersect(v("2.0.0"), %Range{min: v("1.0.0"), max: v("3.0.0")}) ==
             v("2.0.0")

    assert Constraint.intersect(v("4.0.0"), %Range{min: v("1.0.0"), max: v("3.0.0")}) == %Empty{}

    assert Constraint.intersect(v("1.0.0"), %Union{ranges: [v("1.0.0"), v("2.0.0")]}) ==
             v("1.0.0")

    assert Constraint.intersect(v("3.0.0"), %Union{ranges: [v("1.0.0"), v("2.0.0")]}) == %Empty{}
  end

  describe "union/2" do
    test "samples" do
      assert Constraint.union(v("1.0.0"), %Empty{}) == v("1.0.0")
      assert Constraint.union(v("1.0.0"), v("1.0.0")) == v("1.0.0")
      assert Constraint.union(v("1.0.0"), v("2.0.0")) == %Union{ranges: [v("1.0.0"), v("2.0.0")]}

      assert Constraint.union(v("2.0.0"), %Range{min: v("1.0.0"), max: v("3.0.0")}) ==
               %Range{min: v("1.0.0"), max: v("3.0.0")}

      assert Constraint.union(v("3.0.0"), %Range{min: v("1.0.0"), max: v("2.0.0")}) ==
               %Union{ranges: [%Range{min: v("1.0.0"), max: v("2.0.0")}, v("3.0.0")]}

      assert Constraint.union(v("1.0.0"), %Range{min: v("2.0.0"), max: v("3.0.0")}) ==
               %Union{ranges: [v("1.0.0"), %Range{min: v("2.0.0"), max: v("3.0.0")}]}

      assert Constraint.union(v("1.0.0"), %Union{ranges: [v("2.0.0"), v("3.0.0")]}) ==
               %Union{ranges: [v("1.0.0"), v("2.0.0"), v("3.0.0")]}

      assert Constraint.union(v("2.0.0"), %Union{ranges: [v("1.0.0"), v("3.0.0")]}) ==
               %Union{ranges: [v("1.0.0"), v("2.0.0"), v("3.0.0")]}

      assert Constraint.union(v("3.0.0"), %Union{ranges: [v("1.0.0"), v("2.0.0")]}) ==
               %Union{ranges: [v("1.0.0"), v("2.0.0"), v("3.0.0")]}

      assert Constraint.union(
               v("2.0.0"),
               %Union{ranges: [%Range{min: v("1.0.0"), max: v("3.0.0")}, v("4.0.0")]}
             ) ==
               %Union{ranges: [%Range{min: v("1.0.0"), max: v("3.0.0")}, v("4.0.0")]}

      assert Constraint.union(
               v("4.0.0"),
               %Union{ranges: [%Range{min: v("1.0.0"), max: v("3.0.0")}, v("4.0.0")]}
             ) ==
               %Union{ranges: [%Range{min: v("1.0.0"), max: v("3.0.0")}, v("4.0.0")]}

      assert Constraint.union(
               v("5.0.0"),
               %Union{ranges: [%Range{min: v("1.0.0"), max: v("3.0.0")}, v("4.0.0")]}
             ) ==
               %Union{ranges: [%Range{min: v("1.0.0"), max: v("3.0.0")}, v("4.0.0"), v("5.0.0")]}
    end

    property "with empty" do
      check all version <- version() do
        assert Constraint.union(version, %Empty{}) == version
      end
    end

    property "with same version" do
      check all version <- version() do
        assert Constraint.union(version, version) == version
      end
    end

    property "with different version" do
      check all version1 <- version(),
                version2 <- version(),
                version1 != version2 do
        [lower, upper] = Enum.sort([version1, version2], Util.compare(Version))

        expected =
          if Range.predecessor(upper) == lower do
            %Range{min: lower, max: upper, include_min: true, include_max: true}
          else
            %Union{ranges: [lower, upper]}
          end

        assert Constraint.union(version1, version2) == expected
      end
    end

    property "with other types" do
      check all version <- version(),
                constraint <- constraint(),
                version != constraint,
                constraint != %Empty{} do
        assert Constraint.union(version, constraint).__struct__ in [Range, Union]
      end
    end
  end

  property "min/2" do
    check all version1 <- version(),
              version2 <- version() do
      [version1, version2] = Enum.sort([version1, version2], Util.compare(Version))
      assert Constraint.min(version1, version2) == version1
    end
  end

  property "max/2" do
    check all version1 <- version(),
              version2 <- version() do
      [version1, version2] = Enum.sort([version1, version2], Util.compare(Version))
      assert Constraint.max(version1, version2) == version2
    end
  end

  property "to_range/1 gives single version range" do
    check all version <- version() do
      assert Range.single_version?(Constraint.to_range(version))
    end
  end

  test "to_requirement/1" do
    assert Constraint.to_requirement(v("1.2.3")) == "1.2.3"
  end
end
