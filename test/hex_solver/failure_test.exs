defmodule HexSolver.FailureTest do
  use HexSolver.Case, async: true

  alias HexSolver.Failure
  alias HexSolver.Registry.Process, as: Registry

  defp run(dependencies, locked \\ [], overrides \\ []) do
    assert {:error, incompatibility} =
             HexSolver.Solver.run(
               Registry,
               to_dependencies(dependencies),
               to_locked(locked),
               overrides
             )

    Failure.write(incompatibility)
  end

  test "conflicting constraints 1" do
    Registry.put("foo", "1.0.0", [{"bar", "~> 2.0"}])
    Registry.put("bar", "1.0.0", [])
    Registry.put("bar", "2.0.0", [])

    assert run([{"foo", "1.0.0"}, {"bar", "~> 1.0"}]) == """
           Because every version of "foo" depends on "bar ~> 2.0" and "your app" depends on "bar ~> 1.0", no version of "foo" is allowed.
           So, because "your app" depends on "foo 1.0.0", version solving failed.\
           """
  end

  test "conflicting constraints 2" do
    Registry.put("bar", "1.0.0", [{"foo", "1.0.0"}])
    Registry.put("foo", "1.0.0", [])
    Registry.put("foo", "2.0.0", [])

    assert run([{"bar", "1.0.0"}, {"foo", "~> 2.0"}]) == """
           Because "your app" depends on "bar 1.0.0" which depends on "foo 1.0.0", "foo 1.0.0" is required.
           So, because "your app" depends on "foo ~> 2.0", version solving failed.\
           """
  end

  test "doesn't match any versions" do
    Registry.put("foo", "1.0.0", [{"bar", "~> 2.0"}])
    Registry.put("bar", "1.0.0", [])

    assert run([{"foo", "1.0.0"}]) == """
           Because every version of "foo" depends on "bar ~> 2.0" which doesn't match any versions, no version of "foo" is allowed.
           So, because "your app" depends on "foo 1.0.0", version solving failed.\
           """
  end

  test "linear error reporting" do
    Registry.put("foo", "1.0.0", [{"bar", "~> 2.0"}])
    Registry.put("bar", "2.0.0", [{"baz", "~> 3.0"}])
    Registry.put("baz", "1.0.0", [])
    Registry.put("baz", "3.0.0", [])

    assert run([{"foo", "~> 1.0"}, {"baz", "~> 1.0"}]) == """
           Because every version of "foo" depends on "bar ~> 2.0" which depends on "baz ~> 3.0", "foo" requires "baz ~> 3.0".
           So, because "your app" depends on both "baz ~> 1.0" and "foo ~> 1.0", version solving failed.\
           """
  end

  test "branching error reporting" do
    Registry.put("foo", "1.0.0", [{"a", "~> 1.0"}, {"b", "~> 1.0"}])
    Registry.put("foo", "1.1.0", [{"x", "~> 1.0"}, {"y", "~> 1.0"}])
    Registry.put("a", "1.0.0", [{"b", "~> 2.0"}])
    Registry.put("b", "1.0.0", [])
    Registry.put("b", "2.0.0", [])
    Registry.put("x", "1.0.0", [{"y", "~> 2.0"}])
    Registry.put("y", "1.0.0", [])
    Registry.put("y", "2.0.0", [])

    assert run([{"foo", "~> 1.0"}]) == """
               Because "foo < 1.1.0" depends on "a ~> 1.0" which depends on "b ~> 2.0", "foo < 1.1.0" requires "b ~> 2.0".
           (1) So, because "foo < 1.1.0" depends on "b ~> 1.0", "foo < 1.1.0" is forbidden.

               Because "foo >= 1.1.0" depends on "x ~> 1.0" which depends on "y ~> 2.0", "foo >= 1.1.0" requires "y ~> 2.0".
               And because "foo >= 1.1.0" depends on "y ~> 1.0", "foo >= 1.1.0" is forbidden.
               And because "foo < 1.1.0" is forbidden (1), no version of "foo" is allowed.
               So, because "your app" depends on "foo ~> 1.0", version solving failed.\
           """
  end

  test "multiple numbered lines" do
    Registry.put("a", "1.0.0-rc.1", [{"c", "< 1.1.0"}])
    Registry.put("a", "1.0.0", [{"c", "~> 1.0"}])
    Registry.put("c", "0.9.0", [{"d", "> 1.0.0 and < 2.0.0"}])

    Registry.put("c", "1.1.0", [
      {"a", "1.1.0 or 2.0.0"},
      {"b", "~> 1.0.0"},
      {"d", "1.1.0 or 2.0.0"}
    ])

    Registry.put("c", "2.0.0", [{"b", ">= 1.1.0"}, {"d", ">= 0.0.0"}])
    Registry.put("d", "0.9.0", [{"a", "1.1.0 or 2.0.0"}, {"c", "~> 1.0.0"}])
    Registry.put("d", "1.1.0", [{"c", "1.0.0"}])

    assert run([{"a", "~> 1.0.0-rc.1"}]) == """
           (1) Because "a < 1.0.0" depends on "c < 1.1.0" which depends on "d > 1.0.0 and < 2.0.0", "a < 1.0.0" requires "d > 1.0.0 and < 2.0.0".

               Because no versions of "d" match "> 1.0.0 and < 1.1.0" and "d >= 1.1.0" depends on "c 1.0.0", "d > 1.0.0" requires "c 1.0.0".
               And because "a < 1.0.0" requires "d > 1.0.0 and < 2.0.0" (1), "a < 1.0.0" requires "c 1.0.0".
           (2) So, because "a >= 1.0.0" depends on "c ~> 1.0", "a" requires "c ~> 1.0".

               Because no versions of "c" match ">= 1.0.0 and < 1.1.0" and "c >= 1.1.0 and < 2.0.0" depends on "a 1.1.0 or 2.0.0", "c >= 1.0.0 and < 2.0.0" requires "a 1.1.0 or 2.0.0".
               And because "a" requires "c ~> 1.0" (2), "a < 1.1.0 or > 1.1.0 and < 2.0.0 or > 2.0.0" is forbidden.
               So, because "your app" depends on "a ~> 1.0.0-rc.1", version solving failed.\
           """
  end

  test "conjunction lines end with a period" do
    Registry.put("b", "1.0.0", [{"c", ">= 1.1.0"}])
    Registry.put("b", "1.0.0-rc.1", [{"d", "~> 1.0.0-rc.1"}])
    Registry.put("c", "1.1.0", [{"d", "1.1.0 or 2.0.0"}])
    Registry.put("c", "2.0.0", [{"d", ">= 0.0.0"}])
    Registry.put("d", "0.9.0", [{"c", "~> 1.0.0"}])
    Registry.put("d", "1.0.0-rc.1", [{"c", "1.0.0"}])

    assert run([{"b", "~> 1.0.0-rc.1"}]) == """
           (1) Because "d >= 1.0.0-rc.1" depends on "c 1.0.0" and "d < 1.0.0-rc.1" depends on "c ~> 1.0.0", "d" requires "c ~> 1.0.0".
               And because "c < 2.0.0" depends on "d 1.1.0 or 2.0.0", "d < 1.1.0 or > 1.1.0 and < 2.0.0 or > 2.0.0" is forbidden.
               And because "b < 1.0.0" depends on "d ~> 1.0.0-rc.1" and "b >= 1.0.0" depends on "c >= 1.1.0", "b" requires "c >= 1.1.0".
               Because "c < 2.0.0" depends on "d 1.1.0 or 2.0.0" and "c >= 2.0.0" depends on "d >= 0.0.0", "c" requires "d >= 0.0.0".
               And because "d" requires "c ~> 1.0.0" (1), "c < 1.0.0 or >= 1.1.0-0" is forbidden.
               Thus, no version of "b" is allowed.
               So, because "your app" depends on "b ~> 1.0.0-rc.1", version solving failed.\
           """
  end

  test "lines referencing a derived line end with a period" do
    Registry.put("b", "0.9.0", [])
    Registry.put("b", "1.1.0", [{"d", "> 1.0.0 and < 2.0.0"}])
    Registry.put("c", "1.0.0", [{"d", "1.0.0"}])
    Registry.put("c", "1.0.0-rc.1", [{"b", ">= 1.1.0"}])
    Registry.put("d", "1.0.0", [{"b", "~> 1.0"}])

    assert run([{"c", "< 1.1.0"}]) == """
           (1) Because no versions of "b" match ">= 1.0.0 and < 1.1.0" and "b >= 1.1.0" depends on "d > 1.0.0 and < 2.0.0", "b >= 1.0.0" requires "d > 1.0.0 and < 2.0.0".
               And because "c < 1.0.0" depends on "b >= 1.1.0", "c < 1.0.0" requires "d > 1.0.0 and < 2.0.0".
           (2) So, because no versions of "d" match "> 1.0.0 and < 2.0.0" and "c >= 1.0.0" depends on "d 1.0.0", "c" requires "d 1.0.0".

               Because "b >= 1.0.0" requires "d > 1.0.0 and < 2.0.0" which depends on "b ~> 1.0" (1), "d <= 1.0.0 or >= 2.0.0" is forbidden.
               And because "c" requires "d 1.0.0" (2), no version of "c" is allowed.
               So, because "your app" depends on "c < 1.1.0", version solving failed.\
           """
  end

  test "locked" do
    Registry.put("foo", "1.0.0", [])
    Registry.put("foo", "2.0.0", [])

    assert run([{"foo", "~> 2.0"}], [{"foo", "1.0.0"}]) == """
           Because "the lock" specifies "foo 1.0.0" (optional), "foo 1.0.0" is required if "foo" is selected.
           So, because "your app" depends on "foo ~> 2.0", version solving failed.\
           """
  end

  test "optional dependency" do
    Registry.put("foo", "1.0.0", [{"bar", "~> 1.0", optional: true}])
    Registry.put("bar", "1.0.0", [])
    Registry.put("bar", "2.0.0", [])

    assert run([{"foo", "1.0.0"}, {"bar", "2.0.0"}]) == """
           Because every version of "foo" depends on "bar ~> 1.0" (optional) and "your app" depends on "bar 2.0.0", no version of "foo" is allowed.
           So, because "your app" depends on "foo 1.0.0", version solving failed.\
           """
  end

  test "optional dependency of a dependency" do
    Registry.put("b", "1.1.0", [{"c", "1.1.0 or 2.0.0"}])
    Registry.put("c", "1.1.0", [{"d", "~> 1.0.0", optional: true}])
    Registry.put("d", "2.0.0", [])

    assert run([{"b", "~> 1.0"}, {"d", "1.1.0 or 2.0.0"}]) == """
           Because every version of "b" depends on "c 1.1.0 or 2.0.0" which depends on "d ~> 1.0.0" (optional), "b" requires "d ~> 1.0.0" (optional).
           So, because "your app" depends on both "b ~> 1.0" and "d 1.1.0 or 2.0.0", version solving failed.\
           """
  end

  test "locked package from another repo" do
    Registry.put("x", "foo", "1.0.0", [])
    Registry.put("y", "foo", "1.0.0", [])

    assert run([{"foo", "1.0.0", repo: "y"}], [{"foo", "1.0.0", repo: "x"}]) == """
           Because "the lock" specifies "x/foo 1.0.0" (optional), "x/foo 1.0.0" is required if "foo" is selected.
           So, because "your app" depends on "y/foo 1.0.0", version solving failed.\
           """
  end

  test "repo conflict" do
    Registry.put("foo", "1.0.0", [{"baz", "1.0.0", repo: "a"}])
    Registry.put("bar", "1.0.0", [{"baz", "1.0.0", repo: "b"}])
    Registry.put("a", "baz", "1.0.0", [])
    Registry.put("b", "baz", "1.0.0", [])

    assert run([{"foo", "1.0.0"}, {"bar", "1.0.0"}]) == """
           Because every version of "bar" depends on "b/baz 1.0.0" and every version of "foo" depends on "a/baz 1.0.0", "bar" is incompatible with "foo".
           So, because "your app" depends on both "bar 1.0.0" and "foo 1.0.0", version solving failed.\
           """
  end

  test "same dependency on both sides of a collapsed derivation" do
    Registry.put("b", "1.2.0", [{"f", "1.0.0"}])
    Registry.put("d", "1.1.0", [{"f", "~> 1.1", optional: true}])
    Registry.put("d", "1.2.0", [{"f", "~> 1.0", repo: "x", optional: true}])
    Registry.put("f", "1.0.0", [])

    assert run([{"b", ">= 1.0.0"}, {"d", "~> 1.0"}]) == """
           Because "d >= 1.2.0" depends on "x/f ~> 1.0" (optional) and "d < 1.2.0" depends on "f ~> 1.1" (optional), "d" requires "f ~> 1.1" (optional) or "x/f ~> 1.0" (optional).
           And because every version of "b" depends on "f 1.0.0", if "b" and "d" then "x/f ~> 1.0" (optional).
           And because every version of "b" depends on "f 1.0.0", "b" is incompatible with "d".
           So, because "your app" depends on both "b >= 1.0.0" and "d ~> 1.0", version solving failed.\
           """
  end

  test "dependency cycle through a union requirement" do
    Registry.put("b", "1.1.0", [{"c", "> 2.5.0"}])
    Registry.put("c", "3.0.0", [{"b", "~> 1.0.0 or == 1.5.0"}])

    assert run([{"b", "<= 1.5.0 or > 3.0.0"}]) == """
           Because every version of "b" depends on "c > 2.5.0" which depends on "b ~> 1.0.0 or 1.5.0", "b < 1.0.0 or >= 1.1.0-0 and < 1.5.0 or > 1.5.0" is forbidden.
           So, because no versions of "b" match "~> 1.0.0 or 1.5.0" and "your app" depends on "b <= 1.5.0 or > 3.0.0", version solving failed.\
           """
  end

  test "unsatisfiable requirement from an optional and a required dependency" do
    Registry.put("a", "1.1.0", [{"d", "< 0.0.0-0"}])
    Registry.put("b", "3.0.0", [{"d", "< 0.0.0-0", optional: true}, {"a", "~> 1.0"}])

    assert run([{"b", ">= 0.0.0"}]) == """
           Because every version of "b" depends on "a ~> 1.0" which depends on "d empty", "b" requires "d empty".
           So, because "d" doesn't exist and "your app" depends on "b >= 0.0.0", version solving failed.\
           """
  end

  test "unsatisfiable requirements from required and optional dependencies" do
    Registry.put("a", "1.0.0", [{"c", "<= 2.5.0"}])
    Registry.put("c", "1.5.0", [{"a", "< 0.0.0-0"}])
    Registry.put("c", "2.5.0", [{"a", "< 0.0.0-0", optional: true}])

    assert run([{"a", "1.0.0"}]) == """
           Because "c < 2.5.0" depends on "a empty" and "c >= 2.5.0" depends on "a empty" (optional), "c" requires "a empty" (optional).
           So, because "your app" depends on "a 1.0.0" which depends on "c <= 2.5.0", version solving failed.\
           """
  end

  test "sub dependencies" do
    Registry.put("foo", "1.0.0", [])
    Registry.put("foo", "2.0.0", [])

    assert run([
             {"top1", nil, dependencies: [{"foo", "~> 1.0"}]},
             {"top2", nil, dependencies: [{"foo", "~> 2.0"}]}
           ]) == """
           Because every version of "top1" depends on "foo ~> 1.0" and every version of "top2" depends on "foo ~> 2.0", "top1" is incompatible with "top2".
           So, because "your app" depends on both "top1" and "top2", version solving failed.\
           """
  end

  # Projects consolidate String.Chars without the impls from archives, such as
  # Hex which vendors the solver, so formatting can't dispatch on solver structs
  test "formats failures without String.Chars dispatch on solver structs" do
    Registry.put("foo", "1.0.0", [{"bar", "~> 2.0 or ~> 3.0"}])
    Registry.put("bar", "1.0.0", [])
    Registry.put("bar", "2.0.0", [{"baz", "~> 2.0"}])
    Registry.put("baz", "1.0.0", [])

    dispatched =
      trace_string_chars(fn ->
        assert {:error, incompatibility} =
                 HexSolver.Solver.run(
                   Registry,
                   to_dependencies([{"foo", "~> 1.0"}, {"baz", "~> 1.0"}]),
                   [],
                   []
                 )

        Failure.write(incompatibility)
        Failure.write(incompatibility, ansi: true)
        inspect(incompatibility)
      end)

    assert dispatched != []
    refute Enum.any?(dispatched, &solver_struct?/1)
  end

  defp trace_string_chars(fun) do
    tracer = spawn_link(fn -> collect_string_chars([]) end)
    :erlang.trace_pattern({String.Chars, :to_string, 1}, true, [])
    :erlang.trace(self(), true, [:call, {:tracer, tracer}])

    try do
      fun.()
    after
      :erlang.trace(self(), false, [:call])
      :erlang.trace_pattern({String.Chars, :to_string, 1}, false, [])
    end

    ref = :erlang.trace_delivered(self())
    assert_receive {:trace_delivered, _pid, ^ref}
    send(tracer, {:values, self()})
    assert_receive {:values, values}
    values
  end

  defp collect_string_chars(values) do
    receive do
      {:trace, _pid, :call, {String.Chars, :to_string, [value]}} ->
        collect_string_chars([value | values])

      {:values, pid} ->
        send(pid, {:values, values})
    end
  end

  defp solver_struct?(%module{}), do: String.starts_with?(inspect(module), "HexSolver.")
  defp solver_struct?(_value), do: false
end
