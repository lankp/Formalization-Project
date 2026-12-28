/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.Local.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.GlobalFunctionsOverField.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.RamificationAlgebraicClosure

/-!
# The local rings and residue fields of a scheme over a field, as algebras over the field

For a scheme $f \colon X \to \operatorname{Spec}(k)$ over a field and a point $x$ of $X$, the
ring map $k \to \mathcal{O}_{X,x}$ of `AlgebraicGeometry.Scheme.stalkStructureMap` is the map
$k \to \Gamma(X, \mathcal{O}_X)$ followed by the germ at $x$, and it makes the residue field
$\kappa(x)$ a $k$-algebra,
`AlgebraicGeometry.Scheme.residueFieldAlgebraOfStalkStructureMap`.

## Main definitions

* `AlgebraicGeometry.Scheme.residueFieldAlgEquivResidueFieldStalk`: $\kappa(x)$ is the residue
  field of the local ring $\mathcal{O}_{X,x}$, as $k$-algebras.

## Main results

* `AlgebraicGeometry.Scheme.stalkStructureMap_eq_comp`: the map $k \to \mathcal{O}_{X,x}$ is
  $k \to \Gamma(X, \mathcal{O}_X)$ followed by the germ at $x$.
* `AlgebraicGeometry.Scheme.finite_residueField_of_isClosed`: $\kappa(x)$ is finite over $k$ at a
  closed point of a scheme locally of finite type.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)

/-- The ring map $k \to \mathcal{O}_{X,x}$ of a scheme over a field $k$ is the map
$k \to \Gamma(X, \mathcal{O}_X)$ followed by the germ at $x$. -/
theorem stalkStructureMap_eq_comp :
    stalkStructureMap k f x =
      (X.presheaf.germ ⊤ x trivial).hom.comp (baseFieldToGlobalFunctions k f) :=
  rfl

/-- The image of $c \in k$ in $\mathcal{O}_{X,x}$ is the germ at $x$ of its image in
$\Gamma(X, \mathcal{O}_X)$. -/
theorem stalkStructureMap_apply (c : k) :
    stalkStructureMap k f x c =
      (X.presheaf.germ ⊤ x trivial).hom (baseFieldToGlobalFunctions k f c) :=
  rfl

/-- The residue field of a closed point of a scheme locally of finite type over a field $k$ is a
finite extension of $k$ (AxiomMath's `residueField_finite_of_closed_point`, for the $k$-algebra
structure `residueFieldAlgebraOfStalkStructureMap`). -/
theorem finite_residueField_of_isClosed [LocallyOfFiniteType f] (hx : IsClosed {x}) :
    letI := residueFieldAlgebraOfStalkStructureMap k f x
    Module.Finite k (X.residueField x) :=
  residueField_finite_of_closed_point k f x hx

/-- For a point $x$ of a scheme over a field $k$, the residue field $\kappa(x)$ of the scheme
at $x$ is the residue field of the local ring $\mathcal{O}_{X,x}$, as $k$-algebras, the local
ring being a $k$-algebra along `stalkStructureMap`. -/
def residueFieldAlgEquivResidueFieldStalk :
    letI := residueFieldAlgebraOfStalkStructureMap k f x
    letI := (stalkStructureMap k f x).toAlgebra
    X.residueField x ≃ₐ[k] IsLocalRing.ResidueField (X.presheaf.stalk x) :=
  letI := residueFieldAlgebraOfStalkStructureMap k f x
  letI := (stalkStructureMap k f x).toAlgebra
  AlgEquiv.ofRingEquiv (f := RingEquiv.refl _) fun _ ↦ rfl

end AlgebraicGeometry.Scheme
