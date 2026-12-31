/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/FibreSectionsBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyAndBaseChangeAcyclic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatRankOpenUniversal
public import SchemeTheory.CohomologyOfSchemes.CohomologyZeroLinear.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback

/-!
# The restriction to the fibres of the sections over an affine open of the base

Let $\pi : Y \to T$ be proper and flat, let $V \subseteq T$ be an affine open, and let $\mathcal{L}$
be an invertible module on $Y$ without higher cohomology on $\pi^{-1}(V)$. For $t \in V$ the fibre
$Y_t$ is the base change of $\pi^{-1}(V) \to \operatorname{Spec} \Gamma(T, V)$ to $\kappa(t)$. By
cohomology and base change
$\Gamma(\pi^{-1}(V), \mathcal{L}) \otimes \kappa(t) \cong \Gamma(Y_t, \mathcal{L}_t)$, and
$\mathcal{L}_t$ has no higher cohomology. Hence a section $s$ that a $\Gamma(T, V)$-linear form on
$\Gamma(\pi^{-1}(V), \mathcal{L})$ sends to $1$ is nonzero on $Y_t$, and $h^0(\mathcal{L}_t) = 1$ if
the linear form is bijective.

## Main results

* `AlgebraicGeometry.isPullback_fiberιOfMem`: the fibre as a base change.
* `AlgebraicGeometry.pullbackGlobalSections_fiberι_ne_zero`: the section is nonzero on the fibres.
* `AlgebraicGeometry.cohomologyOverField_fiber_of_bijective`: the cohomology of the fibres.

## References

* [Stacks Project, Tag 0B9X](https://stacks.math.columbia.edu/tag/0B9X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

section FibreSquare

variable {Y T : Scheme.{u}} (π : Y ⟶ T) {V : T.Opens} (hV : IsAffineOpen V) (t : T) (ht : t ∈ V)

/-- The ring map $\Gamma(T, V) \to \kappa(t)$ for a point $t$ of an open $V$. It is an abbreviation,
so that the results on composites apply. -/
abbrev residueOfMem : Γ(T, V) ⟶ T.residueField t :=
  T.presheaf.germ V t ht ≫ T.residue t

/-- The morphism $\operatorname{Spec} \kappa(t) \to T$ of a point of an affine open $V$ factors
through $\operatorname{Spec} \Gamma(T, V)$. -/
private theorem fromSpecResidueField_eq_of_mem :
    T.fromSpecResidueField t = Spec.map (residueOfMem t ht) ≫ hV.isoSpec.inv ≫ V.ι := by
  rw [IsAffineOpen.isoSpec_inv_ι, Scheme.fromSpecResidueField,
    ← hV.fromSpecStalk_eq_fromSpecStalk ht, IsAffineOpen.fromSpecStalk, Spec.map_comp,
    Category.assoc]

/-- The inclusion of the fibre over a point $t \in V$ into $\pi^{-1}(V)$. -/
def fiberιOfMem : π.fiber t ⟶ (π ⁻¹ᵁ V).toScheme :=
  IsOpenImmersion.lift (π ⁻¹ᵁ V).ι (π.fiberι t) (by
    rw [Scheme.Hom.range_fiberι, Scheme.Opens.range_ι]
    exact Set.preimage_mono (Set.singleton_subset_iff.2 ht))

/-- The composite of `fiberιOfMem` with the inclusion $\pi^{-1}(V) \to Y$ is the inclusion of the
fibre. -/
@[reassoc (attr := simp)]
theorem fiberιOfMem_ι : fiberιOfMem π t ht ≫ (π ⁻¹ᵁ V).ι = π.fiberι t :=
  IsOpenImmersion.lift_fac _ _ _

/-- The fibre over a point $t$ of an affine open $V$ is the base change of
$\pi^{-1}(V) \to \operatorname{Spec} \Gamma(T, V)$ along
$\operatorname{Spec} \kappa(t) \to \operatorname{Spec} \Gamma(T, V)$. -/
theorem isPullback_fiberιOfMem :
    IsPullback (fiberιOfMem π t ht) (π.fiberToSpecResidueField t) ((π ∣_ V) ≫ hV.isoSpec.hom)
      (Spec.map (residueOfMem t ht)) := by
  have hbig : IsPullback (π.fiberι t) (π.fiberToSpecResidueField t) π
      (T.fromSpecResidueField t) := IsPullback.of_hasPullback _ _
  have hright := (isPullback_morphismRestrict π V).flip
  have hleft : IsPullback (fiberιOfMem π t ht) (π.fiberToSpecResidueField t) (π ∣_ V)
      (Spec.map (residueOfMem t ht) ≫ hV.isoSpec.inv) := by
    refine IsPullback.of_right ?_ ?_ hright
    · simpa [fromSpecResidueField_eq_of_mem hV t ht] using hbig
    · rw [← cancel_mono V.ι]
      simp only [Category.assoc, morphismRestrict_ι, fiberιOfMem_ι_assoc, Scheme.Hom.fiber_fac]
      rw [fromSpecResidueField_eq_of_mem hV t ht]
  exact hleft.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) hV.isoSpec (by simp) (by simp)
    (by simp) (by simp)

end FibreSquare

/-! ### Linear forms and base change -/

/-- The base change of a module to a nonzero ring sends an element on which a linear form has the
value $1$ to a nonzero element. -/
private theorem ne_zero_of_isBaseChange_of_eq_one {A B M N : Type*} [CommRing A] [CommRing B]
    {_ : Algebra A B} [Nontrivial B] [AddCommGroup M] {_ : Module A M} [AddCommGroup N]
    {_ : Module A N} {_ : Module B N} {_ : IsScalarTower A B N} {φ : M →ₗ[A] N}
    (hφ : IsBaseChange B φ) (ℓ : M →ₗ[A] A) {m : M} (hm : ℓ m = 1) : φ m ≠ 0 := by
  intro h
  have := hφ.lift_eq ((Algebra.linearMap A B) ∘ₗ ℓ) m
  rw [h, map_zero] at this
  simp [hm] at this

/-- The base change to a field of a module that is isomorphic to the ring has dimension one. -/
private theorem finrank_eq_one_of_isBaseChange {A B M N : Type*} [CommRing A] [Field B]
    {_ : Algebra A B} [AddCommGroup M] {_ : Module A M} [AddCommGroup N]
    {_ : Module A N} {_ : Module B N} {_ : IsScalarTower A B N} {φ : M →ₗ[A] N}
    (hφ : IsBaseChange B φ) (ℓ : M ≃ₗ[A] A) : Module.finrank B N = 1 := by
  rw [(hφ.equiv.symm.trans ((LinearEquiv.baseChange A B _ _ ℓ).trans
    (Algebra.TensorProduct.rid A B B).toLinearEquiv)).finrank_eq, Module.finrank_self]

/-! ### Sections over an affine open of the base -/

variable {Y T : Scheme.{u}} (π : Y ⟶ T) {V : T.Opens} (hV : IsAffineOpen V)

/-- The ring map $\Gamma(T, V) \to \Gamma(Y, \pi^{-1}(V))$ of the morphism
$\pi^{-1}(V) \to \operatorname{Spec} \Gamma(T, V)$ is that of $\pi$. -/
private theorem map_baseRingHom_morphismRestrict (a : Γ(T, V)) :
    Y.presheaf.map (eqToHom (Scheme.Opens.ι_image_top (π ⁻¹ᵁ V)).symm).op
      (((π ⁻¹ᵁ V).ι.appIso ⊤).inv
        ((DCAG.Cech.baseRingHom ((π ∣_ V) ≫ hV.isoSpec.hom) ⊤).hom a)) = π.app V a := by
  have key := congr($(DCAG.Immersion.appLE_eq_ΓSpecIso_inv_comp_appTop π V hV) a)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at key
  have h2 : (DCAG.Cech.baseRingHom ((π ∣_ V) ≫ hV.isoSpec.hom) ⊤).hom a =
      (((π ∣_ V) ≫ hV.isoSpec.hom).appTop).hom ((Scheme.ΓSpecIso Γ(T, V)).inv.hom a) := by
    simp only [DCAG.Cech.baseRingHom, DCAG.Cech.globalRingHom, CommRingCat.hom_comp,
      RingHom.comp_apply]
    exact congr($((↑(π ⁻¹ᵁ V) : Scheme).presheaf.map_id (op ⊤)) _)
  rw [h2, ← key, Scheme.Opens.ι_appIso]
  change (Y.presheaf.map _ ≫ Y.presheaf.map _) (π.app V a) = _
  rw [← Functor.map_comp]
  exact congr($((Y.presheaf.map_id _).symm.trans (congrArg _ (Subsingleton.elim _ _))) _).symm

/-- The bijection from the global sections of the restriction of $L$ to $\pi^{-1}(V)$ to
$\Gamma(\pi^{-1}(V), L)$. -/
private def sectionsHom (L : Y.Modules) :
    Γ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L, ⊤) →+ Γ(L, π ⁻¹ᵁ V) :=
  (L.presheaf.map (eqToHom (Scheme.Opens.ι_image_top (π ⁻¹ᵁ V)).symm).op).hom.comp
    (Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctorIsoPullback (π ⁻¹ᵁ V).ι).inv.app L)
      ⊤).hom

private theorem sectionsHom_bijective (L : Y.Modules) :
    Function.Bijective (sectionsHom π (V := V) L) :=
  (ConcreteCategory.bijective_of_isIso
    (L.presheaf.map (eqToHom (Scheme.Opens.ι_image_top (π ⁻¹ᵁ V)).symm).op)).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app
      ((Scheme.Modules.restrictFunctorIsoPullback (π ⁻¹ᵁ V).ι).inv.app L) ⊤))

/-- The bijection `sectionsHom` is linear over $\Gamma(T, V)$. -/
private theorem sectionsHom_smul (L : Y.Modules) (a : Γ(T, V))
    (x : Γ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L, ⊤)) :
    sectionsHom π L ((DCAG.Cech.baseRingHom ((π ∣_ V) ≫ hV.isoSpec.hom) ⊤).hom a • x) =
      π.app V a • sectionsHom π L x := by
  change L.presheaf.map _ (Scheme.Modules.Hom.app
    ((Scheme.Modules.restrictFunctorIsoPullback (π ⁻¹ᵁ V).ι).inv.app L) ⊤ _) = _
  rw [Scheme.Modules.Hom.app_smul]
  refine (Scheme.Modules.map_smul L _ (((π ⁻¹ᵁ V).ι.appIso ⊤).inv
    ((DCAG.Cech.baseRingHom ((π ∣_ V) ≫ hV.isoSpec.hom) ⊤).hom a)) _).trans ?_
  rw [map_baseRingHom_morphismRestrict π hV a]
  exact congrArg (π.app V a • ·) rfl

/-- The bijection `sectionsHom` sends the pullback of a global section to its restriction. -/
private theorem sectionsHom_pullbackGlobalSections (L : Y.Modules) (s : Γ(L, ⊤)) :
    sectionsHom π L (pullbackGlobalSections (π ⁻¹ᵁ V).ι L s) =
      L.presheaf.map (homOfLE le_top).op s := by
  have hpb : pullbackGlobalSections (π ⁻¹ᵁ V).ι L s =
      Scheme.Modules.pullbackSection (π ⁻¹ᵁ V).ι L ⊤ ⊤ le_top s :=
    congrArg (fun i ↦ ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L).presheaf.map i _)
      (Subsingleton.elim _ _)
  rw [hpb]
  refine (congrArg (L.presheaf.map _)
    (Scheme.Modules.restrictFunctorIsoPullback_inv_pullbackSection (π ⁻¹ᵁ V).ι L ⊤ ⊤ le_top
      le_top s)).trans ?_
  exact (ConcreteCategory.congr_hom (L.presheaf.map_comp _ _) s).symm.trans
    (congrArg (fun i ↦ L.presheaf.map i s) (Subsingleton.elim _ _))

/-- Let $\lambda$ be a $\Gamma(T, V)$-linear form on $\Gamma(\pi^{-1}(V), L)$ that sends the
restriction of a global section $s$ of $L$ to $1$. Then a linear form on the global sections of the
restriction of $L$ to $\pi^{-1}(V)$ sends the restriction of $s$ to $1$. It is bijective if
$\lambda$ is. -/
private theorem exists_linearMap_pullbackGlobalSections_eq_one (L : Y.Modules) (s : Γ(L, ⊤))
    (lam : Γ(L, π ⁻¹ᵁ V) →+ Γ(T, V))
    (hlam : ∀ (a : Γ(T, V)) (z : Γ(L, π ⁻¹ᵁ V)), lam (π.app V a • z) = a * lam z)
    (hs : lam (L.presheaf.map (homOfLE le_top).op s) = 1) :
    letI := DCAG.Cech.sectionsModule ((π ∣_ V) ≫ hV.isoSpec.hom)
      ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L) ⊤
    ∃ ℓ : Γ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L, ⊤) →ₗ[Γ(T, V)] Γ(T, V),
      ℓ (pullbackGlobalSections (π ⁻¹ᵁ V).ι L s) = 1 ∧
        (Function.Bijective lam → Function.Bijective ℓ) :=
  letI := DCAG.Cech.sectionsModule ((π ∣_ V) ≫ hV.isoSpec.hom)
    ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L) ⊤
  ⟨{ lam.comp (sectionsHom π L) with
      map_smul' := fun a x ↦ (congrArg lam (sectionsHom_smul π hV L a x)).trans (hlam a _) },
    (congrArg lam (sectionsHom_pullbackGlobalSections π L s)).trans hs,
    fun hb ↦ hb.comp (sectionsHom_bijective π L)⟩

/-! ### Cohomology and base change -/

/-- The restriction of an invertible module on $Y$ to $\pi^{-1}(V)$ is quasi-coherent and flat over
$\operatorname{Spec} \Gamma(T, V)$. -/
private theorem isQuasicoherent_and_isFlatOver_pullback_restrict [Flat π] (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L) :
    ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L).IsQuasicoherent ∧
      IsFlatOver ((π ∣_ V) ≫ hV.isoSpec.hom).toLRSHom.toShHom
        ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L) := by
  have hF : DCAG.SheafOfModules.IsInvertible (π ⁻¹ᵁ V).toScheme.presheaf
      (π ⁻¹ᵁ V).toScheme.ringCatSheaf.2 ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L) :=
    DCAG.RingedSpace.modulePullback_isInvertible_of (π ⁻¹ᵁ V).ι.toLRSHom.toShHom L hL
  exact ⟨DCAG.Picard.isQuasicoherent_of_isInvertible _ hF,
    (ProperFlatFibreEulerCharacteristic.isFinitePresentation_and_isFlatOver_of_isInvertible
      _ _ hF).2⟩

include hV in
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic in
/-- Let $\pi : Y \to T$ be proper and flat, let $V$ be an affine open of $T$, and let $L$ be an
invertible module on $Y$ without higher cohomology on $\pi^{-1}(V)$. If a $\Gamma(T, V)$-linear form
on $\Gamma(\pi^{-1}(V), L)$ sends the restriction of a global section $s$ to $1$, then $s$ is
nonzero on the fibre over every point of $V$. -/
theorem pullbackGlobalSections_fiberι_ne_zero [IsProper π] [Flat π] (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
    (hvan : ∀ p : ℕ, 0 < p → Subsingleton
      (((AlgebraicGeometry.moduleGlobalSections (π ⁻¹ᵁ V)).rightDerived p).obj
        ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L)))
    (s : Γ(L, ⊤)) (lam : Γ(L, π ⁻¹ᵁ V) →+ Γ(T, V))
    (hlam : ∀ (a : Γ(T, V)) (z : Γ(L, π ⁻¹ᵁ V)), lam (π.app V a • z) = a * lam z)
    (hs : lam (L.presheaf.map (homOfLE le_top).op s) = 1) (t : T) (ht : t ∈ V) :
    pullbackGlobalSections (π.fiberι t) L s ≠ 0 := by
  set ι := (π ⁻¹ᵁ V).ι
  set F := (Scheme.Modules.pullback ι).obj L
  set f := (π ∣_ V) ≫ hV.isoSpec.hom
  obtain ⟨_, hflat⟩ := isQuasicoherent_and_isFlatOver_pullback_restrict π hV L hL
  obtain ⟨-, hbc⟩ :=
    DCAG.AlgebraicGeometry.ProperFlatGlobalSections.cohomologyBaseChange_of_vanishing
      f F hflat hvan (residueOfMem t ht).hom (isPullback_fiberιOfMem π hV t ht)
  obtain ⟨ℓ, hℓ, -⟩ := exists_linearMap_pullbackGlobalSections_eq_one π hV L s lam hlam hs
  have h1 := ne_zero_of_isBaseChange_of_eq_one hbc ℓ hℓ
  rw [DCAG.AlgebraicGeometry.ProperFlatGlobalSections.pullbackSectionsBaseₗ_top_apply] at h1
  rw [← fiberιOfMem_ι π t ht, ← SectionsEqualizer.pullbackGlobalSections_comp]
  intro h3
  apply h1
  have h4 := congrArg (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp (fiberιOfMem π t ht)
    (π ⁻¹ᵁ V).ι).inv.app L) ⊤) h3
  rw [map_zero] at h4
  exact (congrArg (fun k ↦ Scheme.Modules.Hom.app k ⊤ _)
    ((Scheme.Modules.pullbackComp (fiberιOfMem π t ht) (π ⁻¹ᵁ V).ι).hom_inv_id_app L)).symm.trans h4

include hV in
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic in
/-- Let $\pi : Y \to T$ be proper and flat, let $V$ be an affine open of $T$, and let $L$ be an
invertible module on $Y$ without higher cohomology on $\pi^{-1}(V)$. If a bijective
$\Gamma(T, V)$-linear form on $\Gamma(\pi^{-1}(V), L)$ sends the restriction of a global section to
$1$, then the restriction of $L$ to the fibre over every point of $V$ has no higher cohomology and a
one-dimensional space of global sections. -/
theorem cohomologyOverField_fiber_of_bijective [IsProper π] [Flat π] (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
    (hvan : ∀ p : ℕ, 0 < p → Subsingleton
      (((AlgebraicGeometry.moduleGlobalSections (π ⁻¹ᵁ V)).rightDerived p).obj
        ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L)))
    (s : Γ(L, ⊤)) (lam : Γ(L, π ⁻¹ᵁ V) →+ Γ(T, V))
    (hlam : ∀ (a : Γ(T, V)) (z : Γ(L, π ⁻¹ᵁ V)), lam (π.app V a • z) = a * lam z)
    (hs : lam (L.presheaf.map (homOfLE le_top).op s) = 1) (hbij : Function.Bijective lam)
    (t : T) (ht : t ∈ V) :
    (∀ p : ℕ, 0 < p → Subsingleton (cohomologyOverField (T.residueField t)
      (π.fiberToSpecResidueField t) ((Scheme.Modules.pullback (π.fiberι t)).obj L) p)) ∧
    Module.finrank (T.residueField t) (cohomologyOverField (T.residueField t)
      (π.fiberToSpecResidueField t) ((Scheme.Modules.pullback (π.fiberι t)).obj L) 0) = 1 := by
  set ι := (π ⁻¹ᵁ V).ι
  set F := (Scheme.Modules.pullback ι).obj L
  set f := (π ∣_ V) ≫ hV.isoSpec.hom
  obtain ⟨_, hflat⟩ := isQuasicoherent_and_isFlatOver_pullback_restrict π hV L hL
  obtain ⟨hvan', hbc⟩ :=
    DCAG.AlgebraicGeometry.ProperFlatGlobalSections.cohomologyBaseChange_of_vanishing
      f F hflat hvan (residueOfMem t ht).hom (isPullback_fiberιOfMem π hV t ht)
  obtain ⟨ℓ, -, hℓ⟩ := exists_linearMap_pullbackGlobalSections_eq_one π hV L s lam hlam hs
  let eG : (Scheme.Modules.pullback (π.fiberι t)).obj L ≅
      (Scheme.Modules.pullback (fiberιOfMem π t ht)).obj F :=
    (Scheme.Modules.pullbackCongr (fiberιOfMem_ι π t ht)).symm.app L ≪≫
      ((Scheme.Modules.pullbackComp (fiberιOfMem π t ht) ι).app L).symm
  refine ⟨fun p hp ↦ (ModuleCat.subsingleton_of_isZero
    ((@ModuleCat.isZero_of_subsingleton _ _ _ (hvan' p hp)).of_iso
      (((AlgebraicGeometry.moduleGlobalSections (π.fiber t)).rightDerived p).mapIso eG)) :), ?_⟩
  rw [(cohomologyOverFieldZeroLinearIso (T.residueField t) (π.fiberToSpecResidueField t)
    _).toLinearEquiv.finrank_eq, ((restrictScalarsOverBase (T.residueField t)
      (π.fiberToSpecResidueField t)).mapIso
      ((SheafOfModules.evaluation (π.fiber t).ringCatSheaf (op ⊤)).mapIso
        eG)).toLinearEquiv.finrank_eq]
  exact finrank_eq_one_of_isBaseChange hbc (LinearEquiv.ofBijective ℓ (hℓ hbij))

end AlgebraicGeometry

end
