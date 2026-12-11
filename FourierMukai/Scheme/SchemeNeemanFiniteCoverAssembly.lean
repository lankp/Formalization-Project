/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Scheme.SchemeWeakApproxStatement

/-!
# Closed supports for the scheme statement of Neeman's weak approximability

Operations on closed supports of a scheme (the difference with an open, the pullback along an
isomorphism) and the compactness and set-level predicates that the scheme-level statement of
Neeman's supported weak approximability uses.
-/

@[expose] public section

namespace RelativeFM.SchemeNeemanFiniteCoverAssemblyM5

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry Set
open RelativeFM.SchemeWeakApproxStatementM1

universe u

/-- Pullback of a closed support along an isomorphism of schemes. -/
def isoPreimageClosed {X Y : Scheme.{u}} (e : X ≅ Y)
    (Z : TopologicalSpace.Closeds Y) : TopologicalSpace.Closeds X :=
  ⟨e.hom.homeomorph ⁻¹' (Z : Set Y),
    Z.isClosed.preimage e.hom.homeomorph.continuous⟩

/-- Quasi-compactness of the complement of a closed support, with the
carrier universe fixed explicitly at the definition site. -/
def IsCompactClosedComplement {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X) : Prop :=
  _root_.IsCompact (Z : Set X)ᶜ

end RelativeFM.SchemeNeemanFiniteCoverAssemblyM5
