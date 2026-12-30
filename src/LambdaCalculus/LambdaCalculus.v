(**
 * LambdaCalculus — the lambda-calculus layer.
 *
 * This layer is the source of truth for the lambda / interaction-net round
 * trip. Its first component is the vendored Huet untyped lambda calculus
 * ([LamaGraph.LambdaCalculus.Huet]): a self-contained development of the
 * syntax, reduction, and meta-theory (confluence / Church–Rosser) of the
 * untyped lambda calculus in de Bruijn indices.
 *
 * The Huet tier lives in its own sub-theory
 * ([LamaGraph.LambdaCalculus.Huet]) so that the vendored code is namespaced
 * apart from the round-trip development that will build on top of it. This
 * module is the layer's entry point and documentation anchor; it carries no
 * definitions of its own yet.
 *)
