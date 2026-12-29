/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/LerayForUnboundedGlobalSectionsOfToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSectionsGeneral
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsAndPushforward
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.BoundedBelowRestriction
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import Preliminaries.ModulesOnSites.TensorUnit

/-!
# Leray for unbounded derived global sections along a morphism of ringed topoi

Let `f : (Sh(C), 𝒪_C) ⟶ (Sh(D), 𝒪_D)` be a morphism of ringed topoi in the two-field sense of
Stacks 01D3, part (2): a morphism of the underlying topoi together with the structure map, and
no continuous functor between the underlying sites.  The global-sections clause of Stacks 0D6H
asserts

`RΓ(D, -) ∘ Rf_* = RΓ(C, -)`

as functors `D(𝒪_C) ⟶ D(Γ(𝒪_D))`, the right hand side read through restriction of scalars along
the ring map `Γ(𝒪_D) ⟶ Γ(𝒪_C)` induced by `f`.  This file proves it for every such `f`, with the
unbounded derived functors of the topos framework
(`DCAG.Cohomology.DerivedPushforward.derivedPushforward`), and builds from it the canonical base
change map on global sections

`RΓ(D, K) ⊗^L_{Γ(𝒪_D)} Γ(𝒪_C) ⟶ RΓ(C, Lf^*K)`,

the transpose across the adjunction `- ⊗^L ⊣ res` of Stacks 0GMT of `RΓ(D, -)` applied to the unit
`K ⟶ Rf_* Lf^* K`, followed by the identification above.

## Main definitions

All in the namespace `DCAG.Cohomology.LerayOfToposHom`.

## Implementation notes

*The route.*  It is the one of `LerayForUnboundedGlobalSectionsGeneral.lean`, which proves the
same clause for a morphism of ringed *sites*: global sections are corepresented by the structure
sheaf (`DCAG.Cohomology.SiteModules.coyonedaUnitGlobalSectionsIso`), so the degree-`n`
cohomology of `Γ(D, -)` at a K-injective resolution `s : f_* I ⟶ J` is the map induced by `s` on
morphisms `𝒪_D[0] ⟶ -[n]` in the homotopy category, and that map is bijective by the derived
adjunction `Lf^* ⊣ Rf_*` of Stacks 07A6 and its counit factorization of Stacks 0FPI, both of which
are available for an arbitrary morphism of ringed topoi
(`DCAG.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction`,
`DCAG.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction_counit_fac`).  The one geometric
input is that `Lf^* ⟶ f^*` is invertible at `𝒪_D[0]`, a K-flat complex with flat terms.  The
ringed-site statements cannot be reused: a morphism of ringed topoi has no functor of sites, and
its pullback of modules is a different construction.

*Universes.*  `Γ(C, -)` takes values in `ModuleCat.{max u_C w_C}` and `Γ(D, -) ∘ f_*` in
`ModuleCat.{max u_D w_D}`, for the object universes `u_C`, `u_D` of the sites and the section
universes `w_C`, `w_D`; restriction of scalars does not change the module universe, so the clause
is stated at `C ∈ Type (max u t)`, `D ∈ Type (max u s)` with sections in `Type (max w t s)`, where
both are `max u w t s`.  This covers a crystalline topos, with objects one universe above those of
the Zariski topos it maps to (`t = u + 1`, `s = 0`), as well as two Zariski topoi (`t = s = 0`).
A consumer passes the universes explicitly, the unifier not inverting `max`.

## References

* [Stacks Project, Tag 0D6H](https://stacks.math.columbia.edu/tag/0D6H)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.RingedToposHom
open DCAG.Cohomology.DerivedPushforward
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.SiteModules
open CochainComplex.HomComplex

noncomputable section

namespace DCAG.Cohomology.LerayOfToposHom

universe v v' u u' w w' t s r r'

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance]
  DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy

-- The ambient-universe instances of `DCAG.Cohomology.SiteModules` are stated at
-- `SheafOfModules.{max u v r w}` and leave instance search with a stuck universe constraint at
-- the free universes of this file; the abelian structure comes from `HasSheafify` instead.
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

/-! ### The structure sheaf in degree zero -/

section Unit

universe v₀ u₀ w₀

variable (Y : RingedTopos.{v₀, u₀, w₀})
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})]
  [HasSheafify Y.J AddCommGrpCat.{w₀}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₀}]

omit [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})] in
/-- Every term of the complex `𝒪_Y[0]` is flat: the one in degree zero is the structure sheaf,
flat by `DCAG.SheafOfModules.DerivedTensorProduct.isFlat_unit`, and the others are zero. -/
theorem isFlat_single_unit_X (i : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v₀, u₀, w₀, w₀} (O := Y.O)
      (((CochainComplex.singleFunctor
          (SheafOfModules.{w₀} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)) 0).obj
        (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))).X i) := by
  by_cases h : i = 0
  · subst h
    exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso Y.O
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).symm
      (DCAG.SheafOfModules.DerivedTensorProduct.isFlat_unit (Y := ⟨Y.C, Y.J, Y.O⟩))
  · exact DCAG.SheafOfModules.DerivedTensorProduct.isFlat_of_isZero
      (Y := ⟨Y.C, Y.J, Y.O⟩) _
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i h)

omit [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₀} RingCat.{w₀})] in
/-- The complex `𝒪_Y[0]`, as an object of the unbounded homotopy category, is K-flat with flat
terms: K-flatness is `DCAG.SheafOfModules.isKFlat_single_unit` and the flatness of the terms is
`isFlat_single_unit_X`. -/
theorem isKFlat_single_unit :
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y)
      ((HomotopyCategory.quotient
          (SheafOfModules.{w₀} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
        (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor
            (SheafOfModules.{w₀} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)) 0).obj
          (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)))) :=
  ⟨DCAG.SheafOfModules.isKFlat_single_unit Y.O, isFlat_single_unit_X Y⟩

end Unit

/-! ### The corepresentability argument -/

section Leray

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]
  [IsGrothendieckAbelian.{w}
      (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))]
  [IsGrothendieckAbelian.{w'}
      (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))]
  (f : RingedToposHom X Y)

/-- The comparison `f_* K ⟶ Rf_* K` from degreewise direct image to the derived direct image. -/
abbrev derivedPushforwardUnit :
    pushforwardOnHomotopy f ⟶ DerivedCategory.Qh ⋙ derivedPushforward f :=
  (pushforwardOnHomotopy f).totalRightDerivedUnit DerivedCategory.Qh (sourceQuasiIso X)

omit [IsGrothendieckAbelian.{w'}
    (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))] in
/-- **The derived transposition is the degreewise one.** For `g : P ⟶ f_* K` in the unbounded
homotopy category of `𝒪_D`-modules, transposing `Q(g)` followed by the comparison
`f_* K ⟶ Rf_* K` along the derived adjunction `Lf^* ⊣ Rf_*` gives the comparison
`Lf^* P ⟶ f^* P` followed by the localization of the degreewise transpose of `g`. This is
Stacks 0FPI at `K`, preceded by the naturality of `Lf^* ⟶ f^*` at `g`. -/
theorem derivedAdjunction_homEquiv_symm_qh_map
    (P : HomotopyCategory
        (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
      (ComplexShape.up ℤ))
    (K : HomotopyCategory
        (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))
      (ComplexShape.up ℤ))
    (g : P ⟶ (pushforwardMapHomotopy f).obj K) :
    ((derivedAdjunction f).homEquiv (DerivedCategory.Qh.obj P)
        (DerivedCategory.Qh.obj K)).symm
        (DerivedCategory.Qh.map g ≫ (derivedPushforwardUnit f).app K) =
      (derivedPullbackComparison f).app P ≫ DerivedCategory.Qh.map
        (((pullbackAdjPushforwardMapHomotopy f).homEquiv P K).symm g) := by
  rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    derivedAdjunction_counit_fac f K, Adjunction.homEquiv_counit, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ DerivedCategory.Qh.map
    ((pullbackAdjPushforwardMapHomotopy f).counit.app K))
    ((derivedPullbackComparison f).naturality g)

omit [IsGrothendieckAbelian.{w'}
    (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))] in
/-- **Localization is bijective on morphisms into the direct image of a K-injective complex**,
out of an object at which `Lf^* ⟶ f^*` is invertible:
`Hom_{K(𝒪_D)}(P, f_* I) ⟶ Hom_{D(𝒪_D)}(P, f_* I)` is bijective. Both sides are `Hom(f^* P, I)`,
by the degreewise and by the derived adjunction, and the two identifications agree by
`derivedAdjunction_homEquiv_symm_qh_map`. -/
theorem bijective_qh_map_pushforward_of_isKInjective
    (P : HomotopyCategory
        (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
      (ComplexShape.up ℤ))
    [IsIso ((derivedPullbackComparison f).app P)]
    (I : CochainComplex
        (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) ℤ)
    (hI : I.IsKInjective) :
    Function.Bijective (DerivedCategory.Qh.map :
      (P ⟶ (pushforwardMapHomotopy f).obj
        ((HomotopyCategory.quotient
            (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))
          (ComplexShape.up ℤ)).obj I)) → _) := by
  set Iq := (HomotopyCategory.quotient
      (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))
    (ComplexShape.up ℤ)).obj I with hIq
  have : IsIso ((derivedPushforwardUnit f).app Iq) :=
    DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective _ _ _ _ I hI
  let e₁ : (DerivedCategory.Qh.obj P ⟶ DerivedCategory.Qh.obj
      ((pushforwardMapHomotopy f).obj Iq)) ≃
      (DerivedCategory.Qh.obj P ⟶ (derivedPushforward f).obj (DerivedCategory.Qh.obj Iq)) :=
    (asIso ((derivedPushforwardUnit f).app Iq)).homToEquiv
  let e₂ : (DerivedCategory.Qh.obj ((pullbackMapHomotopy f).obj P) ⟶ DerivedCategory.Qh.obj Iq) ≃
      ((derivedPullback f).obj (DerivedCategory.Qh.obj P) ⟶ DerivedCategory.Qh.obj Iq) :=
    (asIso ((derivedPullbackComparison f).app P)).symm.homFromEquiv
  have hu : Function.Bijective
      (fun q => ((derivedAdjunction f).homEquiv (DerivedCategory.Qh.obj P)
        (DerivedCategory.Qh.obj Iq)).symm (q ≫ (derivedPushforwardUnit f).app Iq)) :=
    (((derivedAdjunction f).homEquiv (DerivedCategory.Qh.obj P)
      (DerivedCategory.Qh.obj Iq)).symm.bijective).comp e₁.bijective
  refine (Function.Bijective.of_comp_iff' hu _).1 ?_
  have hfun : (fun q => ((derivedAdjunction f).homEquiv (DerivedCategory.Qh.obj P)
        (DerivedCategory.Qh.obj Iq)).symm (q ≫ (derivedPushforwardUnit f).app Iq)) ∘
      (DerivedCategory.Qh.map : (P ⟶ (pushforwardMapHomotopy f).obj Iq) → _) =
      e₂ ∘ (DerivedCategory.Qh.map :
          ((pullbackMapHomotopy f).obj P ⟶ Iq) → _) ∘
        ((pullbackAdjPushforwardMapHomotopy f).homEquiv P Iq).symm :=
    funext fun g => derivedAdjunction_homEquiv_symm_qh_map f P Iq g
  have := hI
  exact hfun ▸ (e₂.bijective.comp
    ((CochainComplex.IsKInjective.Qh_map_bijective ((pullbackMapHomotopy f).obj P) I).comp
      ((pullbackAdjPushforwardMapHomotopy f).homEquiv P Iq).symm.bijective))

/-- The image of a quasi-isomorphism in the derived category, through the homotopy category, is
invertible. -/
private theorem isIso_qh_map_quotient_map_of_quasiIso {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} (s : K ⟶ L) (hs : QuasiIso s) :
    IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map s)) := by
  rw [DerivedCategory.isIso_Qh_map_iff, HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomologicalComplex.mem_quasiIso_iff]
  exact hs

omit [IsGrothendieckAbelian.{w'}
    (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))] in
/-- **Postcomposition with a K-injective resolution of `f_* I`, shifted, is bijective** on
morphisms out of an object at which `Lf^* ⟶ f^*` is invertible. Localization is bijective on
morphisms into `(f_* I)⟦n⟧` (by `bijective_qh_map_pushforward_of_isKInjective` at `I⟦n⟧`, the
direct image commuting with the shift) and into `J⟦n⟧`, and in the derived category
postcomposition with `Q(s⟦n⟧)` is bijective because `s⟦n⟧` is a quasi-isomorphism. -/
theorem bijective_postcomp_quotient_shift_of_isKInjective
    (P : HomotopyCategory
        (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
      (ComplexShape.up ℤ))
    [IsIso ((derivedPullbackComparison f).app P)]
    (I : CochainComplex
        (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) ℤ)
    (hI : I.IsKInjective)
    {J : CochainComplex
        (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)) ℤ}
    (s : ((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)
    (hJ : J.IsKInjective) (hs : QuasiIso s) (n : ℤ) :
    Function.Bijective
      (fun a : P ⟶ (HomotopyCategory.quotient
          (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
            (ComplexShape.up ℤ)).obj
          ((((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)⟦n⟧) =>
        a ≫ (HomotopyCategory.quotient
            (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
          (ComplexShape.up ℤ)).map (s⟦n⟧')) := by
  have := hI
  have := hJ
  have := hs
  let Q := HomotopyCategory.quotient
      (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
    (ComplexShape.up ℤ)
  let e : Q.obj (((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj (I⟦n⟧)) ≅
      Q.obj ((((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)⟦n⟧) :=
    Q.mapIso ((((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso
      n).app I)
  have h₀ : Function.Bijective (DerivedCategory.Qh.map : (P ⟶ Q.obj
      (((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj (I⟦n⟧))) → _) :=
    bijective_qh_map_pushforward_of_isKInjective f P (I⟦n⟧) inferInstance
  have hleft : Function.Bijective (DerivedCategory.Qh.map : (P ⟶ Q.obj
      ((((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)⟦n⟧)) → _) := by
    have hc : (DerivedCategory.Qh.map : (P ⟶ Q.obj
          ((((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)⟦n⟧)) → _) ∘
          e.homToEquiv =
        (DerivedCategory.Qh.mapIso e).homToEquiv ∘ (DerivedCategory.Qh.map : (P ⟶ Q.obj
          (((pushforwardModules f).mapHomologicalComplex (ComplexShape.up ℤ)).obj (I⟦n⟧))) → _) :=
      funext fun a => DerivedCategory.Qh.map_comp a e.hom
    exact (Function.Bijective.of_comp_iff _ e.homToEquiv.bijective).1
      (hc ▸ (DerivedCategory.Qh.mapIso e).homToEquiv.bijective.comp h₀)
  have := isIso_qh_map_quotient_map_of_quasiIso (s⟦n⟧') inferInstance
  have hright := CochainComplex.IsKInjective.Qh_map_bijective P (J⟦n⟧)
  have hcomp : (DerivedCategory.Qh.map : (P ⟶ Q.obj (J⟦n⟧)) → _) ∘
        (fun a : P ⟶ Q.obj ((((pushforwardModules f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj I)⟦n⟧) => a ≫ Q.map (s⟦n⟧')) =
      (asIso (DerivedCategory.Qh.map (Q.map (s⟦n⟧')))).homToEquiv ∘
        (DerivedCategory.Qh.map : (P ⟶ Q.obj ((((pushforwardModules f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj I)⟦n⟧)) → _) :=
    funext fun a => DerivedCategory.Qh.map_comp a _
  exact (Function.Bijective.of_comp_iff' hright _).1
    (hcomp ▸ (asIso (DerivedCategory.Qh.map (Q.map (s⟦n⟧')))).homToEquiv.bijective.comp hleft)

omit [IsGrothendieckAbelian.{w}
    (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))]
  [IsGrothendieckAbelian.{w'}
    (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))] in
/-- **The comparison `Lf^* ⟶ f^*` is invertible at `𝒪_D[0]`**, a K-flat complex with flat
terms (Stacks 06YY at the resolving class of Stacks 06YS). -/
theorem isIso_derivedPullbackComparison_app_single_unit :
    IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient
          (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
        (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor
            (SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)) 0).obj
          (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))))) :=
  DCAG.Cohomology.DerivedPullbackCompositionOfToposHom.isIso_derivedPullbackComparison_app_isKFlat
    f _ (isKFlat_single_unit Y)

end Leray

end DCAG.Cohomology.LerayOfToposHom

end

end
