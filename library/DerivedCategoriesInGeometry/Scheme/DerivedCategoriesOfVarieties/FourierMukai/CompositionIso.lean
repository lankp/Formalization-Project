/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/CompositionIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorIndependentBaseChangeIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedVarieties.FourierMukai.ProjectionFormulaDischarged
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
import Preliminaries.Tags.StacksAttribute

/-!
# Composition of Fourier-Mukai functors

Let `S` be a scheme and let `X`, `Y`, `Z` be schemes over `S` whose structure morphisms are
quasi-compact and quasi-separated.  Let `K ∈ D_QCoh(𝒪_{X ×_S Y})` and
`K' ∈ D_QCoh(𝒪_{Y ×_S Z})`.  If `X` and `Z` are tor independent over `S` and `Y ⟶ S` is flat,
then `Φ_{K'} ∘ Φ_K ≅ Φ_{K''}` as functors `D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Z)`, where
`K'' = R pr_{13,*}(L pr_{12}^* K ⊗^𝐋 L pr_{23}^* K')` on `X ×_S Z`.

## Main results

* `AlgebraicGeometry.quasiCoherentFourierMukaiCompNatIso`: **[Stacks, Tag 0FYS]**, the natural
  isomorphism `Φ_{K'} ∘ Φ_K ≅ Φ_{K''}`.

## Implementation notes

The chain of comparisons uses derived base change
`AlgebraicGeometry.derivedBaseChangeIsIsoOnQuasicoherent` [Stacks, Tag 08IB] and the projection
formula `AlgebraicGeometry.projectionFormulaIsIsoOnQuasicoherent` [Stacks, Tag 08EU].

## References

* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules
  (derivedPullback derivedPullbackTensorIso derivedPushforward derivedTensor)
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback derivedPushforward
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

section Comparisons

variable {V W : Scheme.{u}}

/-- `A ⊗^𝐋_{𝒪_W} -`, the derived tensor product with a fixed complex `A` on the left. -/
private abbrev dtenL (W : Scheme.{u}) (A : DerivedCategory W.Modules) :
    DerivedCategory W.Modules ⥤ DerivedCategory W.Modules :=
  (derivedTensorProductFunctor W.toRingedSpace.sheaf).obj A

/-- **[Stacks, Tag 079W] for schemes**, at two factorizations of one morphism:
`R p_* ⋙ R q_* ≅ R p'_* ⋙ R q'_*` when `p ≫ q = p' ≫ q'`, both sides being the derived direct
image along that common composite. -/
private def derivedPushforwardCompIsoEq {U V V' W : Scheme.{u}} (p : U ⟶ V) (q : V ⟶ W) (p' : U ⟶
    V')
    (q' : V' ⟶ W) (hpq : p ≫ q = p' ≫ q') : derivedPushforward p ⋙ derivedPushforward q ≅
      derivedPushforward p' ⋙ derivedPushforward q' := by
  refine derivedPushforwardCompIso p.toLRSHom.toShHom q.toLRSHom.toShHom ≪≫ ?_ ≪≫
    (derivedPushforwardCompIso p'.toLRSHom.toShHom q'.toLRSHom.toShHom).symm
  exact eqToIso (by rw [shHom_comp_eq hpq])

/-- The map `(R p_* E) ⊗^𝐋 A ⟶ R p_*(E ⊗^𝐋 L p^* A)` of the projection formula ([Stacks, Tag 0B53]),
as a natural transformation in `E`. -/
private def dprojectionLeft (p : V ⟶ W) (A : DerivedCategory W.Modules) :
    derivedPushforward p ⋙ (derivedTensor W).flip.obj A ⟶
      (derivedTensor V).flip.obj ((derivedPullback p).obj A) ⋙ derivedPushforward p where
  app E := DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap
    p.toLRSHom.toShHom E A
  naturality _ _ e := DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_natural_left
    p.toLRSHom.toShHom e A

/-- The map `(R p_* E) ⊗^𝐋 A ⟶ R p_*(E ⊗^𝐋 L p^* A)` of the projection formula ([Stacks, Tag 0B53]),
as a natural transformation in `A`. -/
private def dprojectionRight (p : V ⟶ W) (E : DerivedCategory V.Modules) :
    dtenL W ((derivedPushforward p).obj E) ⟶
      derivedPullback p ⋙ dtenL V E ⋙ derivedPushforward p where
  app A := DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap
    p.toLRSHom.toShHom E A
  naturality _ _ a :=
    DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_natural_right
      p.toLRSHom.toShHom E a

/-! ### Associativity and commutativity of the derived tensor product -/

section Monoidal

variable (W : Scheme.{u})

/-- The monoidal structure on `D(𝒪_W)` ([Stacks, Tag 0FPB]), whose tensor bifunctor is
`DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor` on the nose. -/
private abbrev dmonoidal : MonoidalCategory (DerivedCategory W.Modules) :=
  DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal W.toRingedSpace.sheaf

/-- The symmetry `A ⊗^𝐋 B ≅ B ⊗^𝐋 A` of the monoidal structure `dmonoidal` on `D(𝒪_W)`. -/
private abbrev dsymmetric :
    letI := dmonoidal W
    SymmetricCategory (DerivedCategory W.Modules) :=
  DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric W.toRingedSpace.sheaf

/-- **Associativity of the derived tensor product**, as an isomorphism of functors
`(- ⊗^𝐋 A) ⋙ (- ⊗^𝐋 B) ≅ - ⊗^𝐋 (A ⊗^𝐋 B)`.  Only naturality of the associator is used. -/
private def derivedTensorCompIso (A B : DerivedCategory W.Modules) :
    (derivedTensor W).flip.obj A ⋙ (derivedTensor W).flip.obj B ≅
      (derivedTensor W).flip.obj (((derivedTensor W).flip.obj B).obj A) :=
  letI := dmonoidal W
  (tensorRightTensor A B).symm

/-- **Commutativity of the derived tensor product**, as an isomorphism of functors
`- ⊗^𝐋 A ≅ A ⊗^𝐋 -`.  Only naturality of the braiding is used. -/
private def dtenSwapIso (A : DerivedCategory W.Modules) : (derivedTensor W).flip.obj A ≅
    dtenL W A :=
  letI := dmonoidal W
  letI := dsymmetric W
  (BraidedCategory.tensorLeftIsoTensorRight A).symm

end Monoidal

/-! ### The composition of Fourier-Mukai functors -/

section Main

/-- The inclusion of the complexes with quasi-coherent cohomology into the derived category. -/
private abbrev qcohι (W : Scheme.{u}) :
    QuasicoherentDerivedCategory W ⥤ DerivedCategory W.Modules :=
  (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent W.ringCatSheaf)).ι

/-- A natural transformation whiskered on the left by `F` is an isomorphism once it is an
isomorphism at every object of the form `F.obj M`. -/
private lemma isIso_whiskerLeft_of_isIso_app {C D E : Type*} [Category C] [Category D]
    [Category E] (F : C ⥤ D) {G H : D ⥤ E} (α : G ⟶ H) (hα : ∀ M, IsIso (α.app (F.obj M))) :
    IsIso (Functor.whiskerLeft F α) :=
  haveI : ∀ M, IsIso ((Functor.whiskerLeft F α).app M) := hα
  NatIso.isIso_of_isIso_app _

/-- **The last step of the composition** ([Stacks, Tag 0FYS]): the projection formula at a
quasi-compact and quasi-separated `p`, read in the target complex and transported by the
commutativity constraint. For a functor `F` whose values have quasi-coherent cohomology,
`F ⋙ L p^* ⋙ (- ⊗^𝐋 E) ⋙ R p_* ≅ F ⋙ (- ⊗^𝐋 R p_* E)`. -/
private def dprojectionRightIso {C : Type*} [Category C] {V W : Scheme.{u}} (p : V ⟶ W)
    [QuasiCompact p] [QuasiSeparated p] (F : C ⥤ DerivedCategory W.Modules)
    (hF : ∀ M, IsQCohAll (F.obj M)) {E : DerivedCategory V.Modules} (hE : IsQCohAll E) :
    F ⋙ derivedPullback p ⋙ (derivedTensor V).flip.obj E ⋙ derivedPushforward p ≅
      F ⋙ (derivedTensor W).flip.obj ((derivedPushforward p).obj E) := by
  haveI := isIso_whiskerLeft_of_isIso_app F (dprojectionRight p E) fun M =>
    projectionFormulaIsIsoOnQuasicoherent p inferInstance inferInstance E (F.obj M) hE (hF M)
  exact (Functor.isoWhiskerLeft F (dtenSwapIso W ((derivedPushforward p).obj E)) ≪≫
    asIso (Functor.whiskerLeft F (dprojectionRight p E)) ≪≫
    Functor.isoWhiskerLeft (F ⋙ derivedPullback p)
      (Functor.isoWhiskerRight (dtenSwapIso V E).symm (derivedPushforward p))).symm

variable {S X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
  [QuasiCompact h] [QuasiSeparated h]

/-- The functor `M ↦ L pr_{12}^* L p_X^* M ⊗^𝐋 L pr_{12}^* K` on the complexes with quasi-coherent
cohomology. -/
private abbrev pullbackTensorKernel (K : DerivedCategory (pullback f g).Modules) :
    QuasicoherentDerivedCategory X ⥤ DerivedCategory (fourierMukaiTripleProduct f g h).Modules :=
  qcohι X ⋙ derivedPullback (pullback.fst f g) ⋙ derivedPullback (fourierMukaiPr12 f g h) ⋙
    (derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj
      ((derivedPullback (fourierMukaiPr12 f g h)).obj K)

/-- Derived base change along the cartesian square `X ×_S Y ×_S Z ⟶ Y ×_S Z` over
`X ×_S Y ⟶ Y`, [Stacks, Tag 08IB]. -/
private def fourierMukaiCompBaseChange [Flat g] (htor : TorIndependent f h)
    {K : DerivedCategory (pullback f g).Modules} (hK : IsQCohAll K)
    (K' : DerivedCategory (pullback g h).Modules) :
    qcohι X ⋙ fourierMukai f g K ⋙ fourierMukai g h K' ≅
      (qcohι X ⋙ derivedPullback (pullback.fst f g) ⋙ (derivedTensor (pullback f g)).flip.obj K) ⋙
        (derivedPullback (fourierMukaiPr12 f g h) ⋙ derivedPushforward (fourierMukaiPr23 f g h)) ⋙
        (derivedTensor (pullback g h)).flip.obj K' ⋙ derivedPushforward (pullback.snd g h) := by
  have hsq := shHom_comp_eq (isPullback_fourierMukaiPr12_pr23 f g h).w
  haveI := isIso_whiskerLeft_of_isIso_app (qcohι X ⋙ derivedPullback (pullback.fst f g) ⋙
      (derivedTensor (pullback f g)).flip.obj K)
      (dbaseChange (fourierMukaiPr12 f g h) (fourierMukaiPr23 f g h) (pullback.snd f g)
        (pullback.fst g h) hsq) fun M =>
    derivedBaseChangeIsIsoOnQuasicoherent (fourierMukaiPr12 f g h) (fourierMukaiPr23 f g h)
      (pullback.snd f g) (pullback.fst g h) (isPullback_fourierMukaiPr12_pr23 f g h)
      inferInstance inferInstance (torIndependent_fourierMukaiMiddle f g h htor) hsq _
      (isQCohAll_derivedTensor (isQCohAll_derivedPullback _ M.property) hK)
  exact Functor.isoWhiskerRight (asIso (Functor.whiskerLeft
    (qcohι X ⋙ derivedPullback (pullback.fst f g) ⋙ (derivedTensor (pullback f g)).flip.obj K)
    (dbaseChange (fourierMukaiPr12 f g h) (fourierMukaiPr23 f g h) (pullback.snd f g)
      (pullback.fst g h) hsq)))
    ((derivedTensor (pullback g h)).flip.obj K' ⋙ derivedPushforward (pullback.snd g h))

/-- The monoidality of the derived pullback along `pr_{12}`. -/
private def fourierMukaiCompPullback (K : DerivedCategory (pullback f g).Modules)
    (K' : DerivedCategory (pullback g h).Modules) :
    (qcohι X ⋙ derivedPullback (pullback.fst f g) ⋙ (derivedTensor (pullback f g)).flip.obj K) ⋙
        (derivedPullback (fourierMukaiPr12 f g h) ⋙ derivedPushforward (fourierMukaiPr23 f g h)) ⋙
        (derivedTensor (pullback g h)).flip.obj K' ⋙ derivedPushforward (pullback.snd g h) ≅
      pullbackTensorKernel f g h K ⋙ derivedPushforward (fourierMukaiPr23 f g h) ⋙
        (derivedTensor (pullback g h)).flip.obj K' ⋙ derivedPushforward (pullback.snd g h) :=
  Functor.isoWhiskerLeft (qcohι X ⋙ derivedPullback (pullback.fst f g))
    (Functor.isoWhiskerRight (derivedPullbackTensorIso (fourierMukaiPr12 f g h) K)
      (derivedPushforward (fourierMukaiPr23 f g h) ⋙ (derivedTensor (pullback g h)).flip.obj K' ⋙
        derivedPushforward (pullback.snd g h)))

/-- The projection formula at `pr_{23}`, [Stacks, Tag 08EU]. -/
private def fourierMukaiCompProjection {K : DerivedCategory (pullback f g).Modules}
    (hK : IsQCohAll K) {K' : DerivedCategory (pullback g h).Modules} (hK' : IsQCohAll K') :
    pullbackTensorKernel f g h K ⋙ derivedPushforward (fourierMukaiPr23 f g h) ⋙
        (derivedTensor (pullback g h)).flip.obj K' ⋙ derivedPushforward (pullback.snd g h) ≅
      pullbackTensorKernel f g h K ⋙
        (derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj
          ((derivedPullback (fourierMukaiPr23 f g h)).obj K') ⋙
        derivedPushforward (fourierMukaiPr23 f g h) ⋙ derivedPushforward (pullback.snd g h) := by
  haveI := isIso_whiskerLeft_of_isIso_app (pullbackTensorKernel f g h K)
      (dprojectionLeft (fourierMukaiPr23 f g h) K') fun M =>
    projectionFormulaIsIsoOnQuasicoherent (fourierMukaiPr23 f g h) inferInstance inferInstance _ K'
      (isQCohAll_derivedTensor
        (isQCohAll_derivedPullback _ (isQCohAll_derivedPullback _ M.property))
        (isQCohAll_derivedPullback _ hK)) hK'
  exact Functor.isoWhiskerRight (asIso (Functor.whiskerLeft (pullbackTensorKernel f g h K)
    (dprojectionLeft (fourierMukaiPr23 f g h) K'))) (derivedPushforward (pullback.snd g h))

/-- The associativity of the derived tensor product on `X ×_S Y ×_S Z`. -/
private def fourierMukaiCompAssoc (K : DerivedCategory (pullback f g).Modules)
    (K' : DerivedCategory (pullback g h).Modules) :
    pullbackTensorKernel f g h K ⋙
        (derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj
          ((derivedPullback (fourierMukaiPr23 f g h)).obj K') ⋙
        derivedPushforward (fourierMukaiPr23 f g h) ⋙ derivedPushforward (pullback.snd g h) ≅
      qcohι X ⋙ derivedPullback (pullback.fst f g) ⋙ derivedPullback (fourierMukaiPr12 f g h) ⋙
        (derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj
          (fourierMukaiConvolutionTensor f g h K K') ⋙
        derivedPushforward (fourierMukaiPr23 f g h) ⋙ derivedPushforward (pullback.snd g h) :=
  Functor.isoWhiskerLeft
    (qcohι X ⋙ derivedPullback (pullback.fst f g) ⋙ derivedPullback (fourierMukaiPr12 f g h))
    (Functor.isoWhiskerRight
      (derivedTensorCompIso (fourierMukaiTripleProduct f g h)
        ((derivedPullback (fourierMukaiPr12 f g h)).obj K)
          ((derivedPullback (fourierMukaiPr23 f g h)).obj K'))
      (derivedPushforward (fourierMukaiPr23 f g h) ⋙ derivedPushforward (pullback.snd g h)))

/-- The composition isomorphisms `L pr_1^* ≅ L pr_{12}^* L p_X^*` and
`R pr_{3,*} ≅ R p_{Z,*} R pr_{23,*}`, for a complex `E` on `X ×_S Y ×_S Z`. -/
private def fourierMukaiCompOuter
    (E : DerivedCategory (fourierMukaiTripleProduct f g h).Modules) :
    qcohι X ⋙ derivedPullback (pullback.fst f g) ⋙ derivedPullback (fourierMukaiPr12 f g h) ⋙
        (derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj E ⋙
        derivedPushforward (fourierMukaiPr23 f g h) ⋙ derivedPushforward (pullback.snd g h) ≅
      (qcohι X ⋙ derivedPullback (pullback.fst f h)) ⋙ derivedPullback (fourierMukaiPr13 f g h) ⋙
        (derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj E ⋙
        derivedPushforward (fourierMukaiPr13 f g h) ⋙ derivedPushforward (pullback.snd f h) :=
  Functor.isoWhiskerLeft (qcohι X) (Functor.isoWhiskerRight
      (derivedPullbackCompIsoEq (fourierMukaiPr12 f g h) (pullback.fst f g)
        (fourierMukaiPr13 f g h) (pullback.fst f h) (fourierMukaiPr13_fst f g h).symm)
      ((derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj E ⋙
        derivedPushforward (fourierMukaiPr23 f g h) ⋙ derivedPushforward (pullback.snd g h))) ≪≫
    Functor.isoWhiskerLeft (qcohι X ⋙ derivedPullback (pullback.fst f h) ⋙
        derivedPullback (fourierMukaiPr13 f g h) ⋙
          (derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj E)
      (derivedPushforwardCompIsoEq (fourierMukaiPr23 f g h) (pullback.snd g h)
        (fourierMukaiPr13 f g h) (pullback.snd f h)
        ((fourierMukaiPr23_snd f g h).trans (fourierMukaiPr13_snd f g h).symm))

/-- **The composition of Fourier-Mukai functors, before restricting to the quasi-coherent
subcategories**: the composite `Φ_{K'} ∘ Φ_K` and `Φ_{K''}`, read on `D(𝒪_X)` but precomposed with
the inclusion of the complexes with quasi-coherent cohomology, are naturally isomorphic.

The isomorphism is composed of seven steps: derived base change for the cartesian square
`X ×_S Y ×_S Z ⟶ Y ×_S Z` over `X ×_S Y ⟶ Y`, which applies because the two factors are tor
independent over `Y`; the monoidality of derived pullback; the projection formula at `pr_{23}`;
associativity of `⊗^𝐋`; the composition isomorphism `L pr_1^* ≅ L pr_{12}^* L p_X^*`; the
composition isomorphism `R pr_{3,*} ≅ R p_{Z,*} R pr_{23,*}`; and the projection formula at
`pr_{13}`. -/
private def fourierMukaiCompIsoAux [Flat g] (htor : TorIndependent f h)
    {K : DerivedCategory (pullback f g).Modules} (hK : IsQCohAll K)
    {K' : DerivedCategory (pullback g h).Modules} (hK' : IsQCohAll K') :
    qcohι X ⋙ fourierMukai f g K ⋙ fourierMukai g h K' ≅
      qcohι X ⋙ fourierMukai f h (fourierMukaiConvolution f g h K K') :=
  fourierMukaiCompBaseChange f g h htor hK K' ≪≫ fourierMukaiCompPullback f g h K K' ≪≫
    fourierMukaiCompProjection f g h hK hK' ≪≫ fourierMukaiCompAssoc f g h K K' ≪≫
    fourierMukaiCompOuter f g h (fourierMukaiConvolutionTensor f g h K K') ≪≫
    Functor.isoWhiskerRight
      (dprojectionRightIso (fourierMukaiPr13 f g h) (qcohι X ⋙ derivedPullback (pullback.fst f h))
        (fun M => isQCohAll_derivedPullback _ M.property)
        (isQCohAll_fourierMukaiConvolutionTensor f g h hK hK'))
      (derivedPushforward (pullback.snd f h))

/-- **[Stacks, Tag 0FYS].**  Let `S` be a scheme and let `X`, `Y`, `Z` be schemes over `S`
with `f : X ⟶ S`, `g : Y ⟶ S` and `h : Z ⟶ S` quasi-compact and quasi-separated.  Let `K` on
`X ×_S Y` and `K'` on `Y ×_S Z` have quasi-coherent cohomology sheaves, and consider the
Fourier-Mukai functors `Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` and
`Φ_{K'} : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_Z)`.  If `X` and `Z` are tor independent over `S` and `g` is
flat, then `Φ_{K'} ∘ Φ_K ≅ Φ_{K''}` naturally, where
`K'' = R pr_{13,*}(L pr_{12}^* K ⊗^𝐋 L pr_{23}^* K')` on `X ×_S Z`, a complex in
`D_QCoh(𝒪_{X ×_S Z})`.

The derived functors are determined up to canonical isomorphism, so the statement is a natural
isomorphism. -/
@[stacks 0FYS "composition of Fourier-Mukai functors, Phi_{K'} ∘ Phi_K ≅ Phi_{K''} as a \
  natural isomorphism of functors D_QCoh(O_X) to D_QCoh(O_Z), the source's equality of \
  functors", no_expose]
def quasiCoherentFourierMukaiCompNatIso [Flat g] (htor : TorIndependent f h)
    {K : DerivedCategory (pullback f g).Modules}
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (pullback f g).Modules j).obj
      K).IsQuasicoherent)
    {K' : DerivedCategory (pullback g h).Modules}
    (hK' : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (pullback g h).Modules j).obj
      K').IsQuasicoherent) :
    quasiCoherentFourierMukai f g K hK ⋙ quasiCoherentFourierMukai g h K' hK' ≅
      quasiCoherentFourierMukai f h (fourierMukaiConvolution f g h K K')
        (isQuasicoherent_homology_fourierMukaiConvolution f g h hK hK') := by
  refine NatIso.ofComponents (fun M => ObjectProperty.isoMk _
    ((fourierMukaiCompIsoAux f g h htor hK hK').app M)) ?_
  intro M N v
  apply ObjectProperty.hom_ext
  exact (fourierMukaiCompIsoAux f g h htor hK hK').hom.naturality v

end Main

end Comparisons

end AlgebraicGeometry

end
