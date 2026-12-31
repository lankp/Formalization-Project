/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/AffineSliceAlgebraMapArrow.lean
StacksFrontier/AlgebraicGeometry/Topologies/AffineSliceCoveringObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.TopologiesOnSchemes.CoordinateAlgebraComparison

/-!
# Affine objects over an affine object

Let `S` be a scheme, `U` an object of `Over S` with affine total space and `R = Γ(U.left, 𝒪)`. The
objects of `Over U` with affine total space are the spectra of the `R`-algebras.

## Main definitions

* `AlgebraicGeometry.overAffineSliceAlgebra`: for `f : W ⟶ U`, the `R`-algebra `Γ(W.left, 𝒪)`.
* `AlgebraicGeometry.specOverAffineAlgObjIsoMk`: for `W.left` affine, its spectrum over `U` is `f`.
* `AlgebraicGeometry.sectionsTerminalArrowIsoAlgebraMapArrow`: the map on sections of the morphism
  from the spectrum of `A` to the terminal object of `Over U` is the algebra map `R ⟶ A`.

## References

* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology DCAG.CechSite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} (U : Over S) [IsAffine U.left]

/-! ### An algebra and its map on sections -/

/-- The universe lift of an algebra `A` over `Γ(U.left, 𝒪)`, as an algebra over the lifted ring. An
abbreviation, since it is only a name for the target of `AlgebraicTopology.algebraMapArrow`. -/
abbrev overAffineAlgObj (A : Type u) [CommRing A] [Algebra (Γ(U.left, ⊤) : Type u) A] :
    CommAlgCat.{u} (ULift.{u} (Γ(U.left, ⊤) : Type u)) :=
  (algebraMapArrow (Γ(U.left, ⊤) : Type u) A).right

/-- The map on sections of the morphism from the spectrum of `A` over `U` to the terminal object of
`Over U` is the algebra map `Γ(U.left, 𝒪) ⟶ A`. -/
def sectionsTerminalArrowIsoAlgebraMapArrow (A : Type u) [CommRing A]
    [Algebra (Γ(U.left, ⊤) : Type u) A] :
    sectionsTerminalArrow ((overAffineAlgSpec U).obj (op (overAffineAlgObj U A)))
        (overAffineAlgΓ U).leftOp ≅
      algebraMapArrow (Γ(U.left, ⊤) : Type u) A :=
  sectionsTerminalArrowIsoOfAdjunction (overAffineAlgAdjunction U) CommAlgCat.isInitialSelf
    (algebraMapArrow (Γ(U.left, ⊤) : Type u) A).hom

/-! ### The spectrum of the coordinate ring of an object over `U` -/

/-- The algebra structure on `Γ(W.left, 𝒪)` over `Γ(U.left, 𝒪)` given by a morphism `f : W ⟶ U`. -/
@[instance_reducible]
def overAffineSliceAlgebra {W : Over S} (f : W ⟶ U) :
    Algebra (Γ(U.left, ⊤) : Type u) (Γ(W.left, ⊤) : Type u) :=
  f.left.appTop.hom.toAlgebra

/-- The universe lift of `Γ(W.left, 𝒪)` is isomorphic, as an algebra, to the coordinate algebra
`DCAG.Sites.gammaAlg` of `Over.mk f`. -/
def overAffineAlgObjIsoGammaAlg {W : Over S} (f : W ⟶ U) :
    letI := overAffineSliceAlgebra U f
    overAffineAlgObj U (Γ(W.left, ⊤) : Type u) ≅
      (DCAG.Sites.gammaAlg S (𝟭 (Over S)) U).obj (op (Over.mk f)) :=
  letI := overAffineSliceAlgebra U f
  letI : Algebra (ULift.{u} (Γ(U.left, ⊤) : Type u))
      (((DCAG.Sites.gammaAlg S (𝟭 (Over S)) U).obj (op (Over.mk f))) : Type u) :=
    ((DCAG.Sites.gammaAlg S (𝟭 (Over S)) U).obj (op (Over.mk f))).algebra
  { hom := ConcreteCategory.ofHom
      { __ := (ULift.ringEquiv (R := (Γ(W.left, ⊤) : Type u))).toRingHom
        commutes' := fun _ ↦ rfl }
    inv := ConcreteCategory.ofHom
      { __ := (ULift.ringEquiv (R := (Γ(W.left, ⊤) : Type u))).symm.toRingHom
        commutes' := fun _ ↦ rfl }
    hom_inv_id := rfl
    inv_hom_id := rfl }

/-- The spectrum over `U` of the coordinate ring of `W.left` is `Over.mk f`. -/
def specOverAffineAlgObjIsoMk {W : Over S} (f : W ⟶ U) [IsAffine W.left] :
    letI := overAffineSliceAlgebra U f
    (overAffineAlgSpec U).obj (op (overAffineAlgObj U (Γ(W.left, ⊤) : Type u))) ≅ Over.mk f :=
  letI := overAffineSliceAlgebra U f
  ((overAffineAlgSpec U).mapIso
      (overAffineAlgObjIsoGammaAlg U f ≪≫
        (gammaAlgIsoOverAffineAlgΓ U).app (op (Over.mk f))).op).symm ≪≫
    overAffineAlgSpecΓIsoMk U f

/-- The inverse of `AlgebraicGeometry.specOverAffineAlgObjIsoMk`, the spectrum being given by its
structure morphism. -/
def mkIsoMkSpecOverAffineAlgObj {W : Over S} (f : W ⟶ U) [IsAffine W.left] :
    letI := overAffineSliceAlgebra U f
    Over.mk f ≅ Over.mk ((overAffineAlgSpec U).obj
      (op (overAffineAlgObj U (Γ(W.left, ⊤) : Type u)))).hom :=
  letI := overAffineSliceAlgebra U f
  (specOverAffineAlgObjIsoMk U f).symm ≪≫ Over.isoMk (Iso.refl _)

end AlgebraicGeometry
