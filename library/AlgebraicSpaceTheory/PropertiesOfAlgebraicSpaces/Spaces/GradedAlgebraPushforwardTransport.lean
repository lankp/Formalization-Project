/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GradedAlgebraPushforwardTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraAdjunctionEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforwardCompEssentiallySmall
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The direct image of sheaves of graded algebras along a 2-isomorphism

Two morphisms of ringed topoi whose direct images of sheaves of sets are isomorphic, by a
transformation that carries the one structure map to the other, have isomorphic direct images of
sheaves of graded algebras.

## Main definitions

* `DCAG.Sheaves.GradedAlgebraEssentiallySmall.pushforwardNatIsoConjugate`: the conjugate of the
  2-isomorphism, a transformation of the inverse images in the opposite direction.
* `DCAG.Sheaves.GradedAlgebraEssentiallySmall.pushforwardGradedAlgebraIsoAppOfNatIso` and
  `DCAG.Sheaves.GradedAlgebraEssentiallySmall.pushforwardGradedAlgebraFunctorIsoOfNatIso`: the
  isomorphism of direct images, at a single sheaf of graded algebras and as an isomorphism of
  functors.

## Main results

* `DCAG.Sheaves.GradedAlgebraEssentiallySmall.transposedSectionEquiv_natIso` and
  `DCAG.Sheaves.GradedAlgebraEssentiallySmall.pushedSectionEquiv_natIso`: on transposes of local
  sections the 2-isomorphism acts by precomposition with its conjugate.
* `DCAG.Sheaves.GradedAlgebraEssentiallySmall.transposedMultiplicationAt_natIso`: the multiplication
  of a direct image is carried to the multiplication of the other direct image.

## References

* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 09RS](https://stacks.math.columbia.edu/tag/09RS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sites.SheafSection
open scoped DCAG.Sites.SheafSection.OfEssentiallySmall

namespace DCAG.Sheaves.GradedAlgebraEssentiallySmall

universe v u₁ w

/-! ### Transposing against a conjugate pair of adjunctions -/

/-- For adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂` and a transformation
`α : R₁ ⟶ R₂`, transposing `w ≫ α` across the second adjunction is transposing `w` across the first
and precomposing with the conjugate of `α`. -/
private theorem homEquiv_symm_comp_conjugate {C : Type*} [Category C] {D : Type*} [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : R₁ ⟶ R₂) {A : C}
    {M : D} (w : A ⟶ R₁.obj M) :
    (adj₂.homEquiv A M).symm (w ≫ α.app M) =
      ((conjugateEquiv adj₁ adj₂).symm α).app A ≫ (adj₁.homEquiv A M).symm w := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
    Category.assoc, conjugateEquiv_counit_symm adj₁ adj₂ α M, ← Category.assoc,
    ← Category.assoc, ((conjugateEquiv adj₁ adj₂).symm α).naturality w]

/-! ### The transport of the direct image of graded algebras -/

section Transport

variable {X Z : AlgebraicGeometry.RingedTopos.{v, u₁, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Z.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} Z.C]
  (F H : AlgebraicGeometry.RingedToposHom X Z)
  (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)

/-- The conjugate of a 2-isomorphism of morphisms of ringed topoi, a transformation of the inverse
images in the opposite direction. It is the morphism through which the transposed descriptions of
local sections of the two direct images are compared. -/
noncomputable def pushforwardNatIsoConjugate :
    H.toToposHom.inverseImage ⟶ F.toToposHom.inverseImage :=
  (conjugateEquiv F.toToposHom.adj H.toToposHom.adj).symm e.hom

variable (he : F.structureRingMap ≫
  pullbackRingSheafMapOfNatTrans Z.J (SheafOfModules.Tensor.ringSheaf X.O) e.hom =
    H.structureRingMap)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w})] [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- **The transposed description of a local section of a direct image, transported along a
2-isomorphism.**  The 2-isomorphism carries a local section of `F_*M` over `U` to one of `H_*M`, and
the transposed description of the image is the transposed description of the original precomposed
with the conjugate of the 2-isomorphism. -/
theorem transposedSectionEquiv_natIso (U : Z.Cᵒᵖ) (M : Sheaf X.J (Type w))
    (z : (F.toToposHom.pushforward.obj M).obj.obj U) :
    transposedSectionEquiv H U M ((e.hom.app M).hom.app U z) =
      (pushforwardNatIsoConjugate F H e).app
          ((presheafToSheaf Z.J (Type w)).obj (shrinkYoneda.{w}.obj U.unop)) ≫
        transposedSectionEquiv F U M z := by
  change (H.toToposHom.adj.homEquiv _ M).symm
      (sectionEquivSmall Z.J U (H.toToposHom.pushforward.obj M)
        ((e.hom.app M).hom.app U z)) = _
  rw [sectionEquivSmall_comp Z.J U (e.hom.app M) z]
  exact homEquiv_symm_comp_conjugate F.toToposHom.adj H.toToposHom.adj e.hom
    (sectionEquivSmall Z.J U (F.toToposHom.pushforward.obj M) z)

omit [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- `transposedSectionEquiv_natIso` for sheaves of modules: the transposed description of the image
of a local section of `F_*M` under the transported morphism of sheaves of modules. -/
theorem pushedSectionEquiv_natIso (M : SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))
    (U : Z.Cᵒᵖ) (z : (F.pushforwardModules.obj M).val.obj U) :
    pushedSectionEquiv H M U
        ((AlgebraicGeometry.RingedToposHom.pushforwardModulesMapOfNatIso F H e he M).val.app
          U z) =
      (pushforwardNatIsoConjugate F H e).app
          ((presheafToSheaf Z.J (Type w)).obj (shrinkYoneda.{w}.obj U.unop)) ≫
        pushedSectionEquiv F M U z :=
  transposedSectionEquiv_natIso F H e U (DCAG.underlyingModuleSheaf X.J M) z

omit [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- **The multiplication of a direct image of a graded algebra is transported along a
2-isomorphism.**  The degreewise components of the transport carry the multiplication of `F_*A` to
the multiplication of `H_*A`. -/
theorem transposedMultiplicationAt_natIso
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (i j : ℤ) (U : Z.Cᵒᵖ)
    (x : (F.pushforwardModules.obj (A.piece i)).val.obj U)
    (y : (F.pushforwardModules.obj (A.piece j)).val.obj U) :
    (AlgebraicGeometry.RingedToposHom.pushforwardModulesMapOfNatIso F H e he
          (A.piece (i + j))).val.app U (transposedMultiplicationAt F A i j U x y) =
      transposedMultiplicationAt H A i j U
        ((AlgebraicGeometry.RingedToposHom.pushforwardModulesMapOfNatIso F H e he
          (A.piece i)).val.app U x)
        ((AlgebraicGeometry.RingedToposHom.pushforwardModulesMapOfNatIso F H e he
          (A.piece j)).val.app U y) := by
  apply (pushedSectionEquiv H (A.piece (i + j)) U).injective
  rw [pushedSectionEquiv_natIso F H e he (A.piece (i + j)) U
    (transposedMultiplicationAt F A i j U x y)]
  change _ ≫ (pushedSectionEquiv F (A.piece (i + j)) U)
      ((pushedSectionEquiv F (A.piece (i + j)) U).symm _) = _
  rw [Equiv.apply_symm_apply, transposedMultiplicationAt, Equiv.apply_symm_apply,
    pushedSectionEquiv_natIso F H e he (A.piece i) U x,
    pushedSectionEquiv_natIso F H e he (A.piece j) U y, ← Category.assoc, prod.comp_lift]

/-- The direct image of a sheaf of graded algebras, transported along a 2-isomorphism. Its
degreewise components are those of `AlgebraicGeometry.RingedToposHom.pushforwardModulesIsoOfNatIso`,
and multiplicativity is `transposedMultiplicationAt_natIso`. -/
noncomputable def pushforwardGradedAlgebraHomOfNatIso
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    pushforwardGradedAlgebra F A ⟶ pushforwardGradedAlgebra H A where
  app n := AlgebraicGeometry.RingedToposHom.pushforwardModulesMapOfNatIso F H e he (A.piece n)
  map_mul i j U x y := transposedMultiplicationAt_natIso F H e he A i j U x y

/-- The isomorphism of the direct images of a sheaf of graded algebras along two morphisms of ringed
topoi given by a 2-isomorphism between them. -/
noncomputable def pushforwardGradedAlgebraIsoAppOfNatIso
    (A : SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    pushforwardGradedAlgebra F A ≅ pushforwardGradedAlgebra H A where
  hom := pushforwardGradedAlgebraHomOfNatIso F H e he A
  inv := pushforwardGradedAlgebraHomOfNatIso H F e.symm
    (AlgebraicGeometry.RingedToposHom.fSharpRing_comp_pullbackRingSheafMapOfNatTrans_inv
      F H e he) A
  hom_inv_id := SheafOfModules.GradedAlgebra.Hom.ext fun n ↦
    (AlgebraicGeometry.RingedToposHom.pushforwardModulesIsoAppOfNatIso F H e he
      (A.piece n)).hom_inv_id
  inv_hom_id := SheafOfModules.GradedAlgebra.Hom.ext fun n ↦
    (AlgebraicGeometry.RingedToposHom.pushforwardModulesIsoAppOfNatIso F H e he
      (A.piece n)).inv_hom_id

/-- **The direct-image functor of sheaves of graded algebras is transported along a 2-isomorphism of
morphisms of ringed topoi.**  Naturality is naturality of
`AlgebraicGeometry.RingedToposHom.pushforwardModulesIsoOfNatIso` in each degree, the degreewise
components of the direct image of a homomorphism of sheaves of graded algebras being the direct
images of its degreewise components. -/
noncomputable def pushforwardGradedAlgebraFunctorIsoOfNatIso :
    pushforwardGradedAlgebraFunctor F ≅ pushforwardGradedAlgebraFunctor H :=
  NatIso.ofComponents (fun A ↦ pushforwardGradedAlgebraIsoAppOfNatIso F H e he A)
    (fun φ ↦ SheafOfModules.GradedAlgebra.Hom.ext fun n ↦
      (AlgebraicGeometry.RingedToposHom.pushforwardModulesIsoOfNatIso F H e he).hom.naturality
        (φ.app n))

end Transport

end DCAG.Sheaves.GradedAlgebraEssentiallySmall
