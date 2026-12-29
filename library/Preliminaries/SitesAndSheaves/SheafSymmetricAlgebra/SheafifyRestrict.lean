/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/SheafifyRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Restriction to an open commutes with sheafification, for presheaves of modules

Let `X` be a scheme, `U` an open of `X` and `P` a presheaf of `𝒪_X`-modules. This file identifies
the restriction to `U` of the sheafification of `P` with the sheafification of the restriction of
`P`, as sheaves of `𝒪_U`-modules:

`(P^#)|_U ≅ (P|_U)^#`.

Restriction is `AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι`, whose sections over `V` are
`Γ(P, U.ι ''ᵁ V)`; its presheaf-level form is
`DCAG.AlgebraicGeometry.SheafifyRestrict.presheafRestrict`.

The comparison is specialized to the degree-`n` piece of
`AlgebraicGeometry.Scheme.Modules.symmetricAlgebra`, the sheafified sectionwise symmetric algebra
of a module `E` on an arbitrary scheme, and used to reduce its quasi-coherence condition
`DCAG.SymGraded.IsQuasicoherentPieces` to a statement about an affine base. Since the degree-one
piece is isomorphic to `E`, quasi-coherence of all the pieces implies quasi-coherence of `E`.

## Main definitions

* `DCAG.PresheafOfModules.sheafificationIsoOfIsLocallyBijective`: a locally bijective
  comparison into a sheaf of modules identifies the sheafification with that sheaf.

## Main results

* `DCAG.PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective`: sheafification
  inverts a locally bijective morphism of presheaves of modules.

## References

* [Stacks Project, Tag 00WY](https://stacks.math.columbia.edu/tag/00WY)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace DCAG.PresheafOfModules

universe v u t a

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- **Sheafification inverts a locally bijective morphism** of presheaves of modules. -/
theorem isIso_sheafification_map_of_isLocallyBijective
    {P Q : _root_.PresheafOfModules.{a} R₀} (u : P ⟶ Q)
    [_root_.PresheafOfModules.IsLocallyInjective J u]
    [_root_.PresheafOfModules.IsLocallySurjective J u] :
    IsIso ((_root_.PresheafOfModules.sheafification.{a} α).map u) := by
  have h : (MorphismProperty.isomorphisms _).inverseImage
      (_root_.PresheafOfModules.sheafification.{a} α) u := by
    rw [← _root_.PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms α]
    exact J.W_of_isLocallyBijective _
  exact h

/-- **A locally bijective comparison into a sheaf of modules identifies the sheafification.**
Given a sheaf of modules `N` and a locally bijective `u : P ⟶ N`, the sheafification of `P` is
`N`. -/
def sheafificationIsoOfIsLocallyBijective {P : _root_.PresheafOfModules.{a} R₀}
    (N : SheafOfModules.{a} R)
    (u : P ⟶ (SheafOfModules.forget R ⋙ _root_.PresheafOfModules.restrictScalars α).obj N)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u) :
    (_root_.PresheafOfModules.sheafification.{a} α).obj P ≅ N :=
  haveI := hinj
  haveI := hsurj
  haveI := isIso_sheafification_map_of_isLocallyBijective α u
  asIso ((_root_.PresheafOfModules.sheafification.{a} α).map u) ≪≫
    (asIso ((_root_.PresheafOfModules.sheafificationAdjunction.{a} α).counit)).app N

end DCAG.PresheafOfModules

namespace DCAG.AlgebraicGeometry.SheafifyRestrict

universe u

variable {X : Scheme.{u}} (U : X.Opens)

/-! ### Restriction preserves local bijectivity -/

variable {P Q : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj} (v : P ⟶ Q)

/-- The sheafification unit of a presheaf of modules on a scheme is locally surjective. -/
instance isLocallySurjective_sheafifyUnit
    (P : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj) :
    _root_.PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X)
      (_root_.PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) P) :=
  inferInstanceAs (Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf))

/-- The sheafification unit of a presheaf of modules on a scheme is locally injective. -/
instance isLocallyInjective_sheafifyUnit
    (P : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj) :
    _root_.PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology X)
      (_root_.PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) P) :=
  inferInstanceAs (Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf))

end DCAG.AlgebraicGeometry.SheafifyRestrict

end
