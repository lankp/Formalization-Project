/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeVeryAmpleTwist/CanonicalSymSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.SectionsExact.LongExactSequence
public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic
public import SchemeTheory.ConstructionsOfSchemes.Morphism.ChartPullback
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymHom
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualSurjective
public import SchemeTheory.MorphismsOfSchemes.RelativeProjBridge.DegreeOneProducts
public import SchemeTheory.MorphismsOfSchemes.Projective.Basic

/-!
# The relative `Proj` of an algebra generated in degree one

Let `𝒜` be a graded algebra on a scheme `S` with quasi-coherent homogeneous parts that is generated
by `𝒜₁` over `𝒜₀`.

## Main definitions

* `DCAG.CanonicalSymVeryAmple.projHom`: the morphism `Proj_S(ℬ) ⟶ Proj_S(𝒜)` of a homomorphism `𝒜 ⟶
  ℬ` that is defined everywhere.
* `DCAG.RelativeVeryAmpleTwist.canonicalSymProjHom`: the morphism `Proj_S(𝒜) ⟶ 𝐏(𝒜₁)`.

## Main results

* `DCAG.RelativeVeryAmpleTwist.isClosedImmersion_canonicalSymProjHom`: it is a closed immersion.
* `AlgebraicGeometry.isProjective_relativeProj_toBase`: if `𝒜₁` is of finite type, then `Proj_S(𝒜)`
  is projective over `S`.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 07ZK](https://stacks.math.columbia.edu/tag/07ZK)
* [Stacks Project, Tag 07ZR](https://stacks.math.columbia.edu/tag/07ZR)
* [Stacks Project, Tag 0B3U](https://stacks.math.columbia.edu/tag/0B3U)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open DCAG.AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.SymGraded

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra.{u} S} (ψ : SheafGradedAlgebraHom A B)

/-- Over an affine open the map of the rings of sections is surjective in all large degrees. -/
theorem eventually_surjective_gradedAddHom_of_affineSections
    (hψ : EventuallySurjectiveOnAffineSections ψ) {V : S.Opens} (hV : IsAffineOpen V) :
    ∀ᶠ d : ℕ in atTop,
      Function.Surjective (GradedRingHom.gradedAddHom (ψ.sectionHom V) d) :=
  (hψ V hV).mono fun _ hd ↦ surjective_gradedAddHom_of_surjective_sectionPieceHom ψ hd

/-- Over an affine open the morphism of `Proj` is defined everywhere. -/
theorem chartDomain_eq_top_of_affineSections
    (hψ : EventuallySurjectiveOnAffineSections ψ) {V : S.Opens} (hV : IsAffineOpen V) :
    ψ.chartDomain V = ⊤ :=
  RelativeProjChain.mapDomain_eq_top_of_eventually_surjective (A.grading V) (B.grading V)
    (ψ.sectionHom V) (eventually_surjective_gradedAddHom_of_affineSections ψ hψ hV)

/-- If `ψ : 𝒜 ⟶ ℬ` is surjective in all large degrees over affine opens, then the morphism
`Proj_S(ℬ) ⟶ Proj_S(𝒜)` is defined everywhere ([Stacks, Tag 07ZK]). -/
theorem relativeMapDomain_eq_top_of_affineSections
    (hψ : EventuallySurjectiveOnAffineSections ψ) : ψ.relativeMapDomain = ⊤ :=
  (ψ.relativeMapDomain_unique ⊤ fun _ hV ↦
    (chartDomain_eq_top_of_affineSections ψ hψ hV).symm).symm

/-- If `ψ : 𝒜 ⟶ ℬ` is surjective in all large degrees over affine opens, then the morphism
`Proj_S(ℬ) ⟶ Proj_S(𝒜)` is a closed immersion ([Stacks, Tag 07ZI]). -/
@[stacks 07ZI "the closed immersion"]
theorem isClosedImmersion_relativeMapHom_of_affineSections
    (hψ : EventuallySurjectiveOnAffineSections ψ) :
    IsClosedImmersion (RelativeProjMap.relativeMapHom ψ) :=
  RelativeProjMap.of_forall_chart ψ (P := @IsClosedImmersion) fun V ↦
    RelativeProjChain.isClosedImmersion_mapHom_of_eventually_surjective (A.grading V.1)
      (B.grading V.1) (ψ.sectionHom V.1)
      (eventually_surjective_gradedAddHom_of_affineSections ψ hψ V.2)

end DCAG.AlgebraicGeometry.RelativeProjMapDomain

namespace DCAG.CanonicalSymVeryAmple

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra.{u} S} (ψ : SheafGradedAlgebraHom A B)

/-- The isomorphism of `Proj_S(ℬ)` with the domain of definition of its morphism to `Proj_S(𝒜)`, if
this is everything. -/
def topDomainIso (hdom : ψ.relativeMapDomain = ⊤) :
    (relativeProj B).scheme ≅ ψ.relativeMapDomain.toScheme :=
  (relativeProj B).scheme.topIso.symm ≪≫ (relativeProj B).scheme.isoOfEq hdom.symm

/-- The isomorphism `topDomainIso` composed with the inclusion of the domain is the identity. -/
@[reassoc]
theorem topDomainIso_hom_ι (hdom : ψ.relativeMapDomain = ⊤) :
    (topDomainIso ψ hdom).hom ≫ ψ.relativeMapDomain.ι = 𝟙 _ := by
  rw [topDomainIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Scheme.isoOfEq_hom_ι,
    Scheme.toIso_inv_ι]

/-- The morphism `Proj_S(ℬ) ⟶ Proj_S(𝒜)` of a homomorphism `𝒜 ⟶ ℬ`, if it is defined everywhere
([Stacks, Tag 07ZG]). -/
def projHom (hdom : ψ.relativeMapDomain = ⊤) :
    (relativeProj B).scheme ⟶ (relativeProj A).scheme :=
  (topDomainIso ψ hdom).hom ≫ RelativeProjMap.relativeMapHom ψ

/-- The morphism `projHom` is a morphism over `S`. -/
theorem projHom_comp_toBase (hdom : ψ.relativeMapDomain = ⊤) :
    projHom ψ hdom ≫ (relativeProj A).toBase = (relativeProj B).toBase := by
  rw [projHom, Category.assoc, RelativeProjMap.relativeMapHom_comp_toBase,
    topDomainIso_hom_ι_assoc]

/-- The morphism `projHom` is a closed immersion if the morphism on the domain of definition is. -/
private theorem isClosedImmersion_projHom_of (hdom : ψ.relativeMapDomain = ⊤)
    (h : IsClosedImmersion (RelativeProjMap.relativeMapHom ψ)) :
    IsClosedImmersion (projHom ψ hdom) :=
  inferInstanceAs (IsClosedImmersion ((topDomainIso ψ hdom).hom ≫ _))

end DCAG.CanonicalSymVeryAmple

namespace DCAG.RelativeVeryAmpleTwist

variable {S : Scheme.{u}} (A : SheafGradedAlgebra.{u} S)

/-- The map `Sym(𝒜₁) ⟶ 𝒜` takes a section of `𝒜₁` to itself. -/
theorem canonicalSymHom_app_one_apply (U : S.Opens) (a : Γ(A.piece 1, U)) :
    ((canonicalSymHom A).app 1).app U
      (Scheme.Modules.Hom.app (Scheme.Modules.symmetricAlgebraGen S (A.piece 1)) U a) = a := by
  have h := congrArg (fun f : A.piece 1 ⟶ A.piece 1 ↦ (Scheme.Modules.Hom.app f U) a)
    (symmetricAlgebraGen_comp_canonicalSymHom_app_one A)
  simp only [Scheme.Modules.Hom.id_app, CategoryTheory.id_apply] at h
  exact h

/-- The map `Sym(𝒜₁) ⟶ 𝒜` is surjective on sections of degree one. -/
theorem range_canonicalSymHom_sectionPieceHom_one (U : S.Opens) :
    ((canonicalSymHom A).sectionPieceHom U 1).range = ⊤ :=
  top_unique fun a _ ↦
    ⟨Scheme.Modules.Hom.app (Scheme.Modules.symmetricAlgebraGen S (A.piece 1)) U a,
      canonicalSymHom_app_one_apply A U a⟩

/-- The map `Sym(𝒜₁) ⟶ 𝒜` is surjective on sections of positive degree over an affine open. -/
theorem range_canonicalSymHom_sectionPieceHom_succ
    (hgen : ProjRepresentsF1.IsGeneratedInDegreeOne A) {U : S.Opens} (hU : IsAffineOpen U) :
    ∀ d : ℕ, ((canonicalSymHom A).sectionPieceHom U (d + 1)).range = ⊤ := by
  intro d
  induction d with
  | zero => exact range_canonicalSymHom_sectionPieceHom_one A U
  | succ d ih =>
      refine SheafGradedAlgebra.eq_top_of_mul_mem_of_adjoin_eq_top A U (hgen U hU) (d + 1) _ ?_
      intro y x
      obtain ⟨v, rfl⟩ : y ∈ ((canonicalSymHom A).sectionPieceHom U (d + 1)).range := by
        rw [ih]; trivial
      obtain ⟨w, rfl⟩ : x ∈ ((canonicalSymHom A).sectionPieceHom U 1).range := by
        rw [range_canonicalSymHom_sectionPieceHom_one]; trivial
      exact ⟨((symAlgebra (A.piece 1)).mul ((d + 1 : ℕ) : ℤ) 1).app U v w,
        (canonicalSymHom A).app_mul ((d + 1 : ℕ) : ℤ) 1 U v w⟩

/-- The map `Sym(𝒜₁) ⟶ 𝒜` is surjective on sections of large degree over affine opens. -/
theorem eventuallySurjectiveOnAffineSections_canonicalSymHom
    (hgen : ProjRepresentsF1.IsGeneratedInDegreeOne A) :
    EventuallySurjectiveOnAffineSections (canonicalSymHom A) := by
  intro U hU
  refine eventually_atTop.2 ⟨1, fun d hd b ↦ ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e + 1 := ⟨d - 1, by lia⟩
  have hb : b ∈ ((canonicalSymHom A).sectionPieceHom U (e + 1)).range := by
    rw [range_canonicalSymHom_sectionPieceHom_succ A hgen hU]; trivial
  exact hb

variable (hgen : ProjRepresentsF1.IsGeneratedInDegreeOne A)

/-- The morphism `Proj_S(𝒜) ⟶ 𝐏(𝒜₁)` of the map `Sym(𝒜₁) ⟶ 𝒜` ([Stacks, Tag 07ZR]). -/
def canonicalSymProjHom :
    (relativeProj A).scheme ⟶ (relativeProj (symAlgebra (A.piece 1))).scheme :=
  CanonicalSymVeryAmple.projHom (canonicalSymHom A)
    (relativeMapDomain_eq_top_of_affineSections _
      (eventuallySurjectiveOnAffineSections_canonicalSymHom A hgen))

/-- The morphism `Proj_S(𝒜) ⟶ 𝐏(𝒜₁)` is a closed immersion ([Stacks, Tag 07ZR]). -/
@[stacks 07ZR "closed immersion"]
theorem isClosedImmersion_canonicalSymProjHom : IsClosedImmersion (canonicalSymProjHom A hgen) :=
  CanonicalSymVeryAmple.isClosedImmersion_projHom_of _ _
    (isClosedImmersion_relativeMapHom_of_affineSections _
      (eventuallySurjectiveOnAffineSections_canonicalSymHom A hgen))

/-- The morphism `Proj_S(𝒜) ⟶ 𝐏(𝒜₁)` is a morphism over `S`. -/
theorem canonicalSymProjHom_comp_toBase :
    canonicalSymProjHom A hgen ≫ (relativeProj (symAlgebra (A.piece 1))).toBase =
      (relativeProj A).toBase :=
  CanonicalSymVeryAmple.projHom_comp_toBase (canonicalSymHom A) _

end DCAG.RelativeVeryAmpleTwist

namespace AlgebraicGeometry

/-- Let `𝒜` be a graded algebra on `S` with quasi-coherent homogeneous parts that is generated by
`𝒜₁` over `𝒜₀`. If `𝒜₁` is of finite type, then `Proj_S(𝒜)` is projective over `S` ([Stacks, Tag
0B3U]). -/
@[stacks 0B3U]
theorem isProjective_relativeProj_toBase {S : Scheme.{u}}
    (A : DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.{u} S)
    (hgen : DCAG.AlgebraicGeometry.ProjRepresentsF1.IsGeneratedInDegreeOne A)
    (hfin : (A.piece 1).IsFiniteType) :
    IsProjective (relativeProj A).toBase :=
  ⟨A.piece 1, A.isQuasicoherent 1, hfin,
    DCAG.SymGraded.isQuasicoherentPieces_of_isQuasicoherent (A.piece 1),
    DCAG.RelativeVeryAmpleTwist.canonicalSymProjHom A hgen,
    DCAG.RelativeVeryAmpleTwist.isClosedImmersion_canonicalSymProjHom A hgen,
    DCAG.RelativeVeryAmpleTwist.canonicalSymProjHom_comp_toBase A hgen⟩

end AlgebraicGeometry
