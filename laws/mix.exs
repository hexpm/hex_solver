defmodule HexSolverLaws.MixProject do
  use Mix.Project

  def project do
    [
      app: :hex_solver_laws,
      version: "0.1.0",
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
      deps: deps()
    ]
  end

  defp elixirc_paths(:test), do: ["test/support"]
  defp elixirc_paths(_), do: []

  defp deps do
    [
      {:hex_solver, path: ".."},
      {:lynx, github: "josevalim/lynx", ref: "57254878e42fc043c77b94e9841369cd1f2bd185"}
    ]
  end
end
