/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.FieldObjectDivision
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.MonoKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.SingularityCategory
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.StructureSheaf
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.DiagonalIdealLocus
public import TriangulatedCategories.Basic

/-!
# The ideal sheaf of the diagonal of the conic `xy = 25z²` over `ℤ[√-3]`

Let `R = ℤ[√-3]`, let `f : Y ⟶ Spec R` be the conic `xy = 25z²`, and let `𝓘` be the ideal sheaf of
the diagonal of `f`.  The functor that `Φ_𝓘` induces on singularity categories is germwise an
equivalence at every point of `Spec R` other than `𝔭₂ = (2, 1 + √-3)`, and it is not fully faithful
at `𝔭₂`; at the point `(5)` it is the shift by `-1`.  In contrast, for every morphism from the
spectrum of a field `L` to `Spec R`, the integral transform with kernel the ideal sheaf of the
diagonal of `Y_L ⟶ Spec L` kills the structure sheaf of `Y_L`, so that `Φ_𝓘` is fully faithful on
the derived categories at no point of `Spec R`.

## Main results

* `DCAG.Examples.ArithmeticConic.fullyFaithfulLocus_and_equivalenceLocus_conic`: the two
  loci of the singularity categories.
* `DCAG.Examples.ArithmeticConic.nonempty_germTransformSg_conic_iso_shiftFunctor`: the
  functor at the point `(5)`.
* `DCAG.Examples.ArithmeticConic.isZero_fibreTransform_structureObj_conic`: the structure
  sheaf of a fibre is killed.
* `DCAG.Examples.ArithmeticConic.not_faithful_fibreTransform_conic`,
  `…fmLocus_eq_empty_and_FMLocus_eq_empty_conic`: the loci of [GL26] are empty.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 8.5.
* [GL26] Theorem 1.2, Proposition 11.4 and Definition 12.1.
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory CategoryTheory.Limits
open DCAG.BaseChange DCAG.CategoricalPreliminaries DCAG.Examples.Elliptic
  DCAG.IntegralTransform DCAG.IntegralTransform.Elliptic DCAG.Openness
  DCAG.RelativelyPerfect
open DCAG.AlgebraicSpace DCAG.SingularityCategory

universe u

namespace DCAG.Examples.ArithmeticConic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u})

/-- `Spec ℤ[√-3]` lies in every big fppf site. -/
local notation "hR" => Space.contains_spec_of_countable B BaseRing

/-! ### The fibres -/

variable {B} in
/-- The structure sheaf of the spectrum of a field is not zero. -/
theorem not_isZero_structureObj_space {S : Scheme.{u}} {hS : B.Contains S}
    {X : AlgebraicSpaces B S hS} (x : Representative X) : ¬ IsZero (structureObj x.space) :=
  not_isZero_structureObj (DCAG.Examples.globalFunctionsIsField_of_isField _
    (AlgebraicGeometry.isField_sections_of_isoSpecField x.carrier (Iso.refl _)))

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the structure sheaf of a fibre. For every
morphism from the spectrum of a field to `Spec R`, the fibre `Φ_{𝓘_L}` of `Φ_𝓘` kills the structure
sheaf of the fibre `Y_L`, which is not zero.

Source statement: "\Cref{lem:diagonal_ideal_kills_pullbacks} implies
$\Phi_{\mathcal{I}_{\Delta_{f_L}}}(\mathcal{O}_{Y_L})\cong 0$. As $\mathcal{O}_{Y_L}$ is nonzero,
[...]" -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(fibres)"]
theorem isZero_fibreTransform_structureObj_conic (x : Representative (base hR)) :
    IsZero ((IntegralTransform.fibreTransform (conic hR) (conic hR) x.hom
      (idealSheaf (conic hR))).obj
        (structureObj (pullback (conic hR) x.hom))) ∧
      ¬ IsZero (structureObj (pullback (conic hR) x.hom)) := by
  have : IsAffine ((BigFppfOver.toScheme B _ hR).obj (x.siteObject B _ hR (base hR).1)) :=
    isAffine_toScheme_obj_siteObject B _ hR x
  have : AlgebraicGeometry.IsIntegral
      ((BigFppfOver.toScheme B _ hR).obj (x.siteObject B _ hR (base hR).1)) :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of x.carrier)))
  have : IsLocallyNoetherian
      ((BigFppfOver.toScheme B _ hR).obj (x.siteObject B _ hR (base hR).1)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of x.carrier)))
  let f' := pullback.snd (conic hR) x.hom
  have h : IsIso (structureUnit f') :=
    isIso_structureUnit_of_isPullback_conic B (IsPullback.of_hasPullback (conic hR) x.hom)
  obtain ⟨e⟩ := nonempty_baseChangeKernel_idealSheaf_iso (conic hR) x.hom (isProperHom_conic B)
    (isFlatHom_conic B)
  constructor
  · have h0 := isZero_transformOver_idealSheaf_pull f' (isProperHom_snd (isProperHom_conic B))
      (BaseChange.isFlatHom_snd _ _ (isFlatHom_conic B)) h (Dqc_structureObj x.space)
    rw [IntegralTransform.fibreTransform_eq]
    exact h0.of_iso ((transformOverMapIso f' f' e).app _ ≪≫
      (transformOver f' f' (idealSheaf f')).mapIso (pullStructureIso f').symm)
  · have := (pullPushAdj f').isRightAdjoint
    exact fun h0 ↦ not_isZero_structureObj_space x
      (((push f').map_isZero h0).of_iso (asIso (structureUnit f')))

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the fibres. For no morphism from the spectrum of
a field `L` to `Spec R` is the integral transform with kernel the ideal sheaf of the diagonal of
`Y_L ⟶ Spec L` faithful on `D^b_coh(Y_L)`, or on any class of objects which contains the structure
sheaf.

Source statement: "As $\mathcal{O}_{Y_L}$ is nonzero, $\Phi_{\mathcal{I}_{\Delta_{f_L}}}$ is not
faithful on $D^b_{\operatorname{coh}}(Y_L)$." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(not faithful)"]
theorem not_faithful_fibreTransform_conic (x : Representative (base hR))
    {P : ObjectProperty (D B _ hR (pullback (conic hR) x.hom))}
    (hP : P (structureObj (pullback (conic hR) x.hom))) :
    ¬ (P.ι ⋙ IntegralTransform.fibreTransform (conic hR) (conic hR) x.hom
      (idealSheaf (conic hR))).Faithful := by
  intro _
  obtain ⟨h0, h1⟩ := isZero_fibreTransform_structureObj_conic B x
  let O : P.FullSubcategory := ⟨structureObj (pullback (conic hR) x.hom), hP⟩
  have h2 : 𝟙 O = 0 := (P.ι ⋙ IntegralTransform.fibreTransform (conic hR) (conic hR) x.hom
    (idealSheaf (conic hR))).map_injective (h0.eq_of_src _ _)
  exact h1 ((IsZero.iff_id_eq_zero _).2 (congrArg (fun φ ↦ φ.hom) h2))

/-- For no morphism from the spectrum of a field `L` to `Spec R` is the integral transform with
kernel the ideal sheaf of the diagonal of `Y_L ⟶ Spec L` fully faithful on a class of objects which
contains the structure sheaf. -/
theorem not_fullyFaithfulOn_fibreTransform_conic (x : Representative (base hR))
    {P Q : ObjectProperty (D B _ hR (pullback (conic hR) x.hom))}
    (hP : P (structureObj (pullback (conic hR) x.hom))) :
    ¬ FullyFaithfulOn P Q
      (IntegralTransform.fibreTransform (conic hR) (conic hR) x.hom (idealSheaf (conic hR))) := by
  intro hF
  obtain ⟨h, -, _⟩ := CategoricalPreliminaries.fullyFaithfulOn_iff_exists.1 hF
  exact not_faithful_fibreTransform_conic B x hP (Functor.Faithful.of_iso (Q.liftCompιIso _
    fun X ↦ h X.obj X.property))

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the loci of [GL26]: the points at which `Φ_𝓘` is
fully faithful, or an equivalence, in the sense of [GL26, Definition 12.1] form the empty set.

Source statement: "Consequently, the loci of \cite[Theorem 1.2]{GuisadoVillalgordo/Lank:2026}, where
$\Phi_{\mathcal{I}_{\Delta_f}}$ is fiberwise fully faithful or an equivalence on
$D^b_{\operatorname{coh}}$, are both empty." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(loci of GL26)"]
theorem fmLocus_eq_empty_and_FMLocus_eq_empty_conic :
    fmLocus (conic hR) (conic hR) (idealSheaf (conic hR)) = ∅ ∧
      FMLocus (conic hR) (conic hR) (idealSheaf (conic hR)) = ∅ :=
  ⟨Set.eq_empty_of_forall_notMem fun _ hp ↦
      let ⟨x, _, h⟩ := mem_fmLocus_iff.1 hp
      not_fullyFaithfulOn_fibreTransform_conic B x (Dqc_structureObj _) h,
    Set.eq_empty_of_forall_notMem fun _ hp ↦
      let ⟨x, _, h⟩ := mem_FMLocus_iff.1 hp
      not_fullyFaithfulOn_fibreTransform_conic B x (Dqc_structureObj _) h.fullyFaithfulOn⟩

/-! ### The loci of the singularity categories -/

/-- The ideal sheaf of the diagonal of the conic lies in `D^b_coh(Y ×_R Y)`. -/
theorem dbCoh_idealSheaf_conic : DbCoh _ (idealSheaf (conic hR)) :=
  dbCoh_idealSheaf (conic hR) (isNoetherianSpace_base B) (isProperHom_conic B)

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), relative perfectness. The ideal sheaf of the
diagonal of the conic is relatively perfect over each factor of `Y ×_R Y` ([GL26, Lemma 11.1]).

Source statement: "By \cite[Lemma 11.1]{GuisadoVillalgordo/Lank:2026}, $\mathcal{I}_{\Delta_f}$ is
relatively perfect over each factor." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(relatively perfect)"]
theorem isRelPerfOver_idealSheaf_conic :
    IsRelPerfOverFst (conic hR) (conic hR) (idealSheaf (conic hR)) ∧
      IsRelPerfOverSnd (conic hR) (conic hR) (idealSheaf (conic hR)) :=
  isRelativelyPerfect_fst_snd_idealSheaf (conic hR) (isProperHom_conic B) (isFlatHom_conic B)

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the loci of the singularity categories: for the
conic `f : Y ⟶ Spec R`, `R = ℤ[√-3]`, defined by `xy = 25z²`, and the ideal sheaf `𝓘` of its
diagonal, `fm_sg(𝓘)` and `FM_sg(𝓘)` are the complement of the point `𝔭₂ = (2, 1 + √-3)`.

Source statement: "Applying \Cref{prop:explicit_loci_diagonal}, \begin{displaymath}
\operatorname{fm}_{\operatorname{sg}}(\mathcal{I}_{\Delta_f}) =
\operatorname{FM}_{\operatorname{sg}}(\mathcal{I}_{\Delta_f}) = |S|\setminus\{\mathfrak{p}_2\}.
\end{displaymath}" -/
@[paper Lan26g "ex:arithmetic_conic_bundle"]
theorem fullyFaithfulLocus_and_equivalenceLocus_conic :
    fullyFaithfulLocus (conic hR) (conic hR) (idealSheaf (conic hR)) = {pointTwo B}ᶜ ∧
      equivalenceLocus (conic hR) (conic hR) (idealSheaf (conic hR)) = {pointTwo B}ᶜ :=
  have hI := isRelPerfOver_idealSheaf_conic B
  ⟨(fullyFaithfulLocus_idealSheaf _ (isNoetherianSpace_base B) (isProperHom_conic B)
      (isFlatHom_conic B) (dbCoh_idealSheaf_conic B) hI.1 hI.2
      (isIso_structureUnit_conic B)).trans (regularLocus_base B),
    (equivalenceLocus_idealSheaf _ (isNoetherianSpace_base B) (isProperHom_conic B)
      (isFlatHom_conic B) (dbCoh_idealSheaf_conic B) hI.1 hI.2
      (isIso_structureUnit_conic B)).trans (regularLocus_base B)⟩

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the functor at the point `(5)`: for every étale
germ `(U, u)` of `Spec R` at `(5)`, with morphism `t : Spec 𝒪_{U,u} ⟶ Spec R`, the functor that the
base change of `𝓘` along `t` induces on `D_sg(Y ×_R Spec 𝒪_{U,u})` is isomorphic to `[-1]`.  This
category is not zero, by `exists_not_isZero_dsg_conic`.

Source statement: "Since $T$ is regular, the proof of \Cref{prop:explicit_loci_diagonal} shows the
functor induced on $D_{\operatorname{sg}}(Y\times_S T)$ is naturally isomorphic to $[-1]$."  There
`T` is the spectrum of `R_{(5)}`, the case of the germ given by the identity of `Spec R`. -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(shift)"]
theorem nonempty_germTransformSg_conic_iso_shiftFunctor
    (s : EtaleGerm (base hR) (pointFive B)) :
    Nonempty (germTransformSg (conic hR) (conic hR) (isNoetherianSpace_base B)
        (isProperHom_conic B) (isFlatHom_conic B) (isProperHom_conic B) (isFlatHom_conic B)
        (dbCoh_idealSheaf_conic B) (isRelPerfOver_idealSheaf_conic B).1
        (isRelPerfOver_idealSheaf_conic B).2 s ≅
      shiftFunctor (Dsg (pullback (conic hR) s.localHom)) (-1 : ℤ)) :=
  nonempty_germTransformSg_idealSheaf_iso_shiftFunctor _ _ _ _ _ _ _ s
    ((s.isRegularSpace_localSpace_iff (isNoetherianSpace_base B)).2
      (regularLocus_base B ▸ pointFive_ne_pointTwo B))

end DCAG.Examples.ArithmeticConic
