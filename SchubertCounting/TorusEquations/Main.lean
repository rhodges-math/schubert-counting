module

public import SchubertCounting.TorusEquations.Monomial
public import SchubertCounting.TorusEquations.Count
public import SchubertCounting.TorusEquations.Jacobian

/-!
# Monomial equations on a torus

The system `x ^ P = c` on `(Kˣ)^d`, for an integer matrix `P` with `det P ≠ 0` over an
algebraically closed field of characteristic zero: its `|det P|` solutions, obtained from the
Smith normal form of `P`, and the invertibility of its Jacobian at each of them.
-/

@[expose] public section
