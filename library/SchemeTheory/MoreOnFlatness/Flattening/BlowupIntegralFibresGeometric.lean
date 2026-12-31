/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresGeometric.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.Descent.LocalOnTarget.RegularImmersion
public import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Algebra
public import SchemeTheory.Divisors.Norm.NonvanishingLocus
public import SchemeTheory.MoreOnFlatness.Flat.BlowupFlattening
public import SchemeTheory.MoreOnFlatness.Flattening.BlowupChartGeometric
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormulaGeneral
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationFromAffine
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic

/-!
# Blowups that make a module free at a point of every fibre

## Main results

* `AlgebraicGeometry.exists_idealSheafData_forall_blowUp_exists_free_of_rank`: let `S` be affine,
  `f : X ⟶ S` affine, flat and of finite presentation with geometrically integral fibres, and `F` a
  quasi-coherent module of finite type on `X` whose stalks at the generic points of the fibres over
  the open where `s` is invertible are free of rank `r`. After a blowup in a finitely generated
  ideal with support the complement of this open, the strict transform of `F` is free of rank `r`
  near some point of every fibre.

## References

* [Stacks Project, Tag 0810](https://stacks.math.columbia.edu/tag/0810)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

universe u

namespace DCAG.Blowup

/-! ### A point of the base change over a point of a chart -/

section Chart

variable {S X : Scheme.{u}} [IsAffine X] (f : X ⟶ S) (ℐ : S.IdealSheafData) (U : S.affineOpens)
  {a : Γ(S, U.1)} [Fact (a ∈ ℐ.ideal U)] (hUX : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U.1)

/-- The prime ideal of `Γ(S, U)[ℐ(U)/a]` given by a point of the chart at `a`. -/
private def chartPrime (z : blowUpChartImage ℐ U (a := a)) : PrimeSpectrum (Blowup (ℐ.ideal U) a) :=
  PrimeSpectrum.comap (chartSectionRingIsoBlowup ℐ U (a := a)).inv.hom
    ((isAffineOpen_blowUpChartImage ℐ U).primeIdealOf z)

/-- The projection of the base change to the chart is the inclusion of the second factor of
`Γ(X, ⊤) ⊗ Γ(S, U)[ℐ(U)/a]`. -/
private theorem chartBaseChangeSectionAlgEquiv_symm_appLE
    (t : Γ(blowUp ℐ, blowUpChartImage ℐ U (a := a))) :
    letI : Algebra Γ(S, U.1) Γ(X, ⊤) := (f.appLE U.1 ⊤ hUX).hom.toAlgebra
    letI : Algebra Γ(X, ⊤) Γ(Limits.pullback f (blowUpToBase ℐ),
        chartBaseChangeOpen f ℐ U (a := a) ⊤) :=
      ((pullback.fst f (blowUpToBase ℐ)).appLE ⊤ (chartBaseChangeOpen f ℐ U (a := a) ⊤)
        (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a) (UX := ⊤))).hom.toAlgebra
    (chartBaseChangeSectionAlgEquiv f ℐ U (isAffineOpen_top X) hUX).symm
        (((pullback.snd f (blowUpToBase ℐ)).appLE (blowUpChartImage ℐ U (a := a))
          (chartBaseChangeOpen f ℐ U (a := a) ⊤)
          (chartBaseChangeOpen_le_preimage_snd f ℐ U (a := a) (UX := ⊤))).hom t) =
      Algebra.TensorProduct.includeRight ((chartSectionRingIsoBlowup ℐ U (a := a)).hom.hom t) := by
  let : Algebra Γ(S, U.1) Γ(X, ⊤) := (f.appLE U.1 ⊤ hUX).hom.toAlgebra
  let : Algebra Γ(X, ⊤) Γ(Limits.pullback f (blowUpToBase ℐ),
      chartBaseChangeOpen f ℐ U (a := a) ⊤) :=
    ((pullback.fst f (blowUpToBase ℐ)).appLE ⊤ (chartBaseChangeOpen f ℐ U (a := a) ⊤)
      (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a) (UX := ⊤))).hom.toAlgebra
  refine (AlgEquiv.symm_apply_eq _).mpr (Eq.trans ?_ (chartBaseChangeSectionAlgEquiv_includeRight
    f ℐ U (isAffineOpen_top X) hUX _).symm)
  exact congrArg _ ((chartSectionRingIsoBlowup ℐ U (a := a)).hom_inv_id_apply t).symm

/-- Let `z` be a point of the chart at `a` whose prime ideal generates a prime ideal of
`Γ(X, ⊤) ⊗ Γ(S, U)[ℐ(U)/a]` with the same contraction.  For every `g` outside this prime ideal there
is a point of the base change over `z` at which `g` is invertible. -/
private theorem exists_point_of_notMem (z : blowUpChartImage ℐ U (a := a)) :
    letI : Algebra Γ(S, U.1) Γ(X, ⊤) := (f.appLE U.1 ⊤ hUX).hom.toAlgebra
    letI : Algebra Γ(X, ⊤) Γ(Limits.pullback f (blowUpToBase ℐ),
        chartBaseChangeOpen f ℐ U (a := a) ⊤) :=
      ((pullback.fst f (blowUpToBase ℐ)).appLE ⊤ (chartBaseChangeOpen f ℐ U (a := a) ⊤)
        (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a) (UX := ⊤))).hom.toAlgebra
    ∀ (_ : ((chartPrime ℐ U z).asIdeal.map (Algebra.TensorProduct.includeRight :
          Blowup (ℐ.ideal U) a →ₐ[Γ(S, U.1)]
            Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup (ℐ.ideal U) a)).IsPrime)
      (_ : ((chartPrime ℐ U z).asIdeal.map (Algebra.TensorProduct.includeRight :
          Blowup (ℐ.ideal U) a →ₐ[Γ(S, U.1)]
            Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup (ℐ.ideal U) a)).comap
              (Algebra.TensorProduct.includeRight : Blowup (ℐ.ideal U) a →ₐ[Γ(S, U.1)]
                Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup (ℐ.ideal U) a) = (chartPrime ℐ U z).asIdeal)
      (g : Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup (ℐ.ideal U) a)
      (_ : g ∉ (chartPrime ℐ U z).asIdeal.map Algebra.TensorProduct.includeRight),
      ∃ q : Spec Γ(Limits.pullback f (blowUpToBase ℐ), chartBaseChangeOpen f ℐ U (a := a) ⊤),
        chartBaseChangeSectionAlgEquiv f ℐ U (isAffineOpen_top X) hUX g ∉ q.asIdeal ∧
          pullback.snd f (blowUpToBase ℐ) ((isAffineOpen_chartBaseChangeOpen f ℐ U
            (isAffineOpen_top X) hUX).fromSpec q) = z := by
  let : Algebra Γ(S, U.1) Γ(X, ⊤) := (f.appLE U.1 ⊤ hUX).hom.toAlgebra
  let : Algebra Γ(X, ⊤) Γ(Limits.pullback f (blowUpToBase ℐ),
      chartBaseChangeOpen f ℐ U (a := a) ⊤) :=
    ((pullback.fst f (blowUpToBase ℐ)).appLE ⊤ (chartBaseChangeOpen f ℐ U (a := a) ⊤)
      (chartBaseChangeOpen_le_preimage_fst f ℐ U (a := a) (UX := ⊤))).hom.toAlgebra
  intro hprime hcomap g hg
  let e := chartBaseChangeSectionAlgEquiv f ℐ U (a := a) (isAffineOpen_top X) hUX
  let hO := isAffineOpen_blowUpChartImage ℐ U (a := a)
  let q : Spec Γ(Limits.pullback f (blowUpToBase ℐ), chartBaseChangeOpen f ℐ U (a := a) ⊤) :=
    PrimeSpectrum.comap (e.symm : _ →+* _) ⟨_, hprime⟩
  refine ⟨q, fun h ↦ hg ?_, ?_⟩
  · change e.symm (e g) ∈ (⟨_, hprime⟩ : PrimeSpectrum _).asIdeal at h
    rwa [e.symm_apply_apply] at h
  have hq : Spec.map ((pullback.snd f (blowUpToBase ℐ)).appLE _ _
      (chartBaseChangeOpen_le_preimage_snd f ℐ U (a := a) (UX := ⊤))) q = hO.primeIdealOf z := by
    refine PrimeSpectrum.ext (Ideal.ext fun t ↦ ?_)
    change e.symm (((pullback.snd f (blowUpToBase ℐ)).appLE _ _ _).hom t) ∈
      (⟨_, hprime⟩ : PrimeSpectrum _).asIdeal ↔ _
    rw [chartBaseChangeSectionAlgEquiv_symm_appLE, ← Ideal.mem_comap, hcomap]
    exact iff_of_eq (congrArg (· ∈ (hO.primeIdealOf z).asIdeal)
      ((chartSectionRingIsoBlowup ℐ U (a := a)).hom_inv_id_apply t))
  rw [← Scheme.Hom.comp_apply, ← IsAffineOpen.SpecMap_appLE_fromSpec _ hO _
    (chartBaseChangeOpen_le_preimage_snd f ℐ U (a := a) (UX := ⊤)), Scheme.Hom.comp_apply, hq,
    hO.fromSpec_primeIdealOf]

/-- Let `X` be flat over `U` with geometrically integral fibres.  Suppose that for every prime ideal
`p'` of `Γ(S, U)[ℐ(U)/a]` the quotient of the base change of `Γ(F, ⊤)` by the torsion with respect
to `a` is free of rank `r` after inverting an element outside the extension of `p'`.  Then over
every point of the chart at `a` there is a point near which the strict transform of `F` is free of
rank `r`. -/
private theorem exists_restrict_iso_free_of_chart (F : X.Modules) [F.IsQuasicoherent] (r : ℕ)
    (z : blowUpChartImage ℐ U (a := a)) (I : Ideal Γ(S, U.1)) (hI : ℐ.ideal U = I) :
    letI : Algebra Γ(S, U.1) Γ(X, ⊤) := (f.appLE U.1 (⊤ : X.Opens) hUX).hom.toAlgebra
    Module.Flat Γ(S, U.1) Γ(X, ⊤) →
    (∀ (p : Ideal Γ(S, U.1)) (hp : p.IsPrime), letI := hp
      Algebra.IsGeometricallyIntegral p.ResidueField (p.Fiber Γ(X, ⊤))) →
    letI : Fact (a ∈ I) := ⟨hI ▸ Fact.out⟩
    (∀ (p' : Ideal (Blowup I a)), p'.IsPrime →
        ∃ g : Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup I a,
          g ∉ Ideal.map Algebra.TensorProduct.includeRight p' ∧
          Nonempty (LocalizedModule (Submonoid.powers g)
            (((Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup I a) ⊗[Γ(X, ⊤)] Γ(F, ⊤)) ⧸
              Submodule.torsion' (Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup I a)
                ((Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup I a) ⊗[Γ(X, ⊤)] Γ(F, ⊤))
                (Submonoid.powers (algebraMap Γ(X, ⊤) (Γ(X, ⊤) ⊗[Γ(S, U.1)] Blowup I a)
                  (algebraMap Γ(S, U.1) Γ(X, ⊤) a))))
            ≃ₗ[Localization.Away g] (Fin r → Localization.Away g))) →
      ∃ (W : (Limits.pullback f (blowUpToBase ℐ)).Opens)
        (x : ↥(Limits.pullback f (blowUpToBase ℐ))),
        x ∈ W ∧ (pullback.snd f (blowUpToBase ℐ)).base x = z ∧
        Nonempty ((DCAG.StrictTransform.sheaf f (blowUpToBase ℐ) (exceptionalIdeal ℐ) F).restrict
          W.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin r))) := by
  subst hI
  let : Algebra Γ(S, U.1) Γ(X, ⊤) := (f.appLE U.1 (⊤ : X.Opens) hUX).hom.toAlgebra
  intro hflat hfibre hchart
  have := (chartPrime ℐ U z).isPrime
  obtain ⟨g, hg, hfree⟩ := hchart _ this
  obtain ⟨hprime, hcomap⟩ := Ideal.isPrime_map_comap_includeRight (R := Γ(S, U.1))
    (A := Γ(X, ⊤)) hfibre (Blowup (ℐ.ideal U) a) (chartPrime ℐ U z).asIdeal
  obtain ⟨q, hq, hqz⟩ := exists_point_of_notMem f ℐ U hUX z hprime hcomap g hg
  obtain ⟨W, hW, h⟩ := exists_restrict_iso_free_of_basis_away
    (DCAG.StrictTransform.sheaf f (blowUpToBase ℐ) (exceptionalIdeal ℐ) F)
    (isAffineOpen_chartBaseChangeOpen f ℐ U (isAffineOpen_top X) hUX) _ r q hq
    (nonempty_free_sections_chartBaseChange f F ℐ U hUX r g hfree)
  exact ⟨W, _, hW, hqz, h⟩

end Chart

end DCAG.Blowup

namespace AlgebraicGeometry

/-- The morphism on global sections, for the whole schemes as opens. -/
private theorem appLE_top {S X : Scheme.{u}} (f : X ⟶ S) :
    f.appLE (⊤ : S.Opens) (⊤ : X.Opens) le_top = f.appTop :=
  Scheme.Hom.appLE_eq_app f

/-! ### Generic points of the fibres -/

/-- Let `f : X ⟶ S` be a flat morphism of affine schemes and `p` a prime ideal of `Γ(S, ⊤)` that
generates a prime ideal of `Γ(X, ⊤)`.  The point of this prime ideal lies over `p`, and its closure
contains the fibre over `p`. -/
private theorem fibre_subset_closure_fromSpec {S X : Scheme.{u}} [IsAffine S] [IsAffine X]
    (f : X ⟶ S) [Flat f] (p : PrimeSpectrum Γ(S, ⊤)) (q : PrimeSpectrum Γ(X, ⊤))
    (hq : q.asIdeal = p.asIdeal.map (f.appLE ⊤ ⊤ le_top).hom) :
    f ((isAffineOpen_top X).fromSpec q) = (isAffineOpen_top S).fromSpec p ∧
      f ⁻¹' {(isAffineOpen_top S).fromSpec p} ⊆ closure {(isAffineOpen_top X).fromSpec q} := by
  have hf (y : Spec Γ(X, ⊤)) : f ((isAffineOpen_top X).fromSpec y) =
      (isAffineOpen_top S).fromSpec (PrimeSpectrum.comap (f.appLE ⊤ ⊤ le_top).hom y) := by
    rw [← Scheme.Hom.comp_apply, ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top S)
      (isAffineOpen_top X) le_top]
    rfl
  have hflat : (f.appLE ⊤ ⊤ le_top).hom.Flat := by
    rw [appLE_top]
    exact f.flat_appTop
  refine ⟨(hf q).trans (congrArg _ (PrimeSpectrum.ext ?_)), fun x hx ↦ ?_⟩
  · have := hq ▸ q.isPrime
    change q.asIdeal.comap _ = _
    rw [hq]
    exact comap_map_eq_of_flat_isPrime _ hflat p.asIdeal this
  · obtain ⟨y, rfl⟩ : ∃ y, (isAffineOpen_top X).fromSpec y = x :=
      ⟨_, (isAffineOpen_top X).fromSpec_primeIdealOf ⟨x, trivial⟩⟩
    have := (isAffineOpen_top S).isOpenImmersion_fromSpec
    have hy := (isAffineOpen_top S).fromSpec.isOpenEmbedding.injective ((hf y).symm.trans hx)
    refine specializes_iff_mem_closure.mp (((PrimeSpectrum.le_iff_specializes q y).mp ?_).map
      (isAffineOpen_top X).fromSpec.continuous)
    change q.asIdeal ≤ y.asIdeal
    rw [hq, Ideal.map_le_iff_le_comap]
    exact (congrArg PrimeSpectrum.asIdeal hy).ge

/-- Let `f : X ⟶ S` be a flat morphism of affine schemes.  If the stalks of `F` at the generic
points of the fibres over the points where `s` is invertible are free of rank `r`, then so are the
localizations of the sections of `F` at the prime ideals generated by the prime ideals without `s`.
-/
private theorem nonempty_free_localizedModule_of_stalk_rank
    {S X : Scheme.{u}} [IsAffine S] [IsAffine X] (f : X ⟶ S) [Flat f]
    (F : X.Modules) [F.IsQuasicoherent] (s : Γ(S, ⊤)) (r : ℕ)
    (hrank : ∀ x : X, f.base x ∈ S.basicOpen s → f.base ⁻¹' {f.base x} ⊆ closure {x} →
      letI := DCAG.ModuleStalkSpecialization.stalkModule F x
      Nonempty (Module.Basis (Fin r) (X.presheaf.stalk x) (F.presheaf.stalk x)))
    (p : Ideal Γ(S, ⊤)) (hp : p.IsPrime) (hs : s ∉ p)
    (hq : (p.map (f.appLE ⊤ ⊤ le_top).hom).IsPrime) :
    letI := hq
    Nonempty (LocalizedModule (p.map (f.appLE ⊤ ⊤ le_top).hom).primeCompl Γ(F, ⊤)
      ≃ₗ[Localization (p.map (f.appLE ⊤ ⊤ le_top).hom).primeCompl]
        (Fin r → Localization (p.map (f.appLE ⊤ ⊤ le_top).hom).primeCompl)) := by
  let q : PrimeSpectrum Γ(X, ⊤) := ⟨_, hq⟩
  obtain ⟨hx, hcl⟩ := fibre_subset_closure_fromSpec f ⟨p, hp⟩ q rfl
  have hq' : (isAffineOpen_top X).primeIdealOf ⟨(isAffineOpen_top X).fromSpec q, trivial⟩ = q :=
    primeIdealOf_fromSpec (isAffineOpen_top X) q
  have h := DCAG.ModuleStalkSpecialization.nonempty_linearEquiv_pi_of_basis_stalk F
    (isAffineOpen_top X) (x := (isAffineOpen_top X).fromSpec q) trivial r (hrank _ ?_ ?_)
  · rw [hq'] at h
    exact h
  · refine (congrArg (· ∈ S.basicOpen s) hx).mpr
      ((IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf
        (isAffineOpen_top S) s ⟨(isAffineOpen_top S).fromSpec ⟨p, hp⟩, trivial⟩).mpr ?_)
    rwa [show (isAffineOpen_top S).primeIdealOf _ = ⟨p, hp⟩ from
      primeIdealOf_fromSpec (isAffineOpen_top S) ⟨p, hp⟩]
  · exact (congrArg (fun y ↦ f ⁻¹' {y} ⊆ closure _) hx).mpr hcl

/-! ### Morphisms of affine schemes and their sections -/

/-- A morphism of affine schemes with geometrically integral fibres gives an algebra with
geometrically integral fibres. -/
private theorem isGeometricallyIntegral_fiber {S X : Scheme.{u}} [IsAffine S] [IsAffine X]
    (f : X ⟶ S) [GeometricallyIntegral f] (p : Ideal Γ(S, ⊤)) (hp : p.IsPrime) :
    letI : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI := hp
    Algebra.IsGeometricallyIntegral p.ResidueField (p.Fiber Γ(X, ⊤)) := by
  let : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appLE ⊤ ⊤ le_top).hom.toAlgebra
  have : MorphismProperty.RespectsIso (@GeometricallyIntegral) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have e : Arrow.mk f ≅ Arrow.mk (Spec.map f.appTop) :=
    Arrow.isoMk X.isoSpec S.isoSpec (by simpa using Scheme.isoSpec_hom_naturality f)
  have h : GeometricallyIntegral (Spec.map f.appTop) :=
    (MorphismProperty.arrow_mk_iso_iff (P := @GeometricallyIntegral) e).mp ‹_›
  refine (geometricallyIntegral_fiberToSpecResidueField_iff Γ(S, ⊤) Γ(X, ⊤) ⟨p, hp⟩).mp ?_
  rw [show algebraMap Γ(S, ⊤) Γ(X, ⊤) = f.appTop.hom from
    congrArg (·.hom) (appLE_top f), CommRingCat.ofHom_hom]
  exact (GeometricallyIntegral.iff_geometricallyIntegral_fiber (Spec.map f.appTop)).mp h ⟨p, hp⟩

/-- Let `F` be a quasi-coherent module on an affine scheme.  If its restriction to the open where
`b` is invertible is of finite presentation, then so is the module of its sections after inverting
`b`. -/
private theorem finitePresentation_localizedModule_of_restrict {X : Scheme.{u}} [IsAffine X]
    (F : X.Modules) [F.IsQuasicoherent] (b : Γ(X, ⊤))
    (hF : (F.restrict (X.basicOpen b).ι).IsFinitePresentation) :
    Module.FinitePresentation (Localization.Away b)
      (LocalizedModule (Submonoid.powers b) Γ(F, ⊤)) := by
  have := DCAG.AlgebraicGeometry.FinitePresentationLocal.finitePresentation_sections_of_restrict F
    ((isAffineOpen_top X).basicOpen b) hF
  let := DCAG.AlgebraicGeometry.QuasicoherentBaseChange.moduleOfLE F (X.basicOpen_le b)
  have : IsScalarTower Γ(X, ⊤) Γ(X, X.basicOpen b) Γ(F, X.basicOpen b) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsLocalizedModule.Away b
      (DCAG.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ F (X.basicOpen_le b)) :=
    DCAG.AlgebraicGeometry.QcohPushforwardOpen.isLocalizedModule_restrictₗ_of_eq F
      isCompact_univ (isQuasiSeparated_univ (α := X)) _ rfl (X.basicOpen_le b)
  exact Module.FinitePresentation.of_isLocalizedModule_of_isLocalization (Submonoid.powers b)
    (A₁ := Γ(X, X.basicOpen b)) (A₂ := Localization.Away b)
    (DCAG.AlgebraicGeometry.QuasicoherentBaseChange.restrictₗ F (X.basicOpen_le b))
    (LocalizedModule.mkLinearMap _ Γ(F, ⊤))

/-- If the prime ideals that contain `J` are those that contain `s`, then the support of the ideal
sheaf of `J` is the complement of the open where `s` is invertible. -/
private theorem support_ofIdealTop_eq_compl_basicOpen {S : Scheme.{u}} [IsAffine S]
    (J : Ideal Γ(S, ⊤)) (s : Γ(S, ⊤)) (hJ : ∀ p : Ideal Γ(S, ⊤), p.IsPrime → (s ∈ p ↔ J ≤ p)) :
    ((Scheme.IdealSheafData.ofIdealTop J).support : Set S) = (↑(S.basicOpen s))ᶜ := by
  refine Set.ext fun x ↦ ?_
  have hx (t : Γ(S, ⊤)) : x ∈ S.basicOpen t ↔
      t ∉ ((isAffineOpen_top S).primeIdealOf ⟨x, trivial⟩).asIdeal :=
    IsAffineOpen.mem_basicOpen_iff_notMem_primeIdealOf (isAffineOpen_top S) t ⟨x, trivial⟩
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.mem_zeroLocus_iff, Set.mem_compl_iff,
    SetLike.mem_coe, hx, not_not, hJ _ ((isAffineOpen_top S).primeIdealOf ⟨x, trivial⟩).isPrime]
  exact forall₂_congr fun t _ ↦ (not_congr (hx t)).trans not_not

/-- Let `S` be affine, `s` a function on `S`, `f : X ⟶ S` affine, flat and of finite presentation
with geometrically integral fibres, and `F` a quasi-coherent module of finite type on `X` that is of
finite presentation over the open where `s` is invertible.  Suppose that the stalks of `F` at the
generic points of the fibres over this open are free of rank `r`.  There is a finitely generated
ideal with support the complement of the open, such that over every point of the blowup there is a
point near which the strict transform of `F` is free of rank `r`. -/
@[stacks 0810 "the scheme-level form"]
theorem exists_idealSheafData_forall_blowUp_exists_free_of_rank
    {S X : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [IsAffineHom f] [Flat f]
    [GeometricallyIntegral f] (hf : AlgebraicGeometry.FinitePresentation f)
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (s : Γ(S, ⊤)) (r : ℕ)
    (hFU : (F.restrict (f ⁻¹ᵁ S.basicOpen s).ι).IsFinitePresentation)
    (hrank : ∀ x : X, f.base x ∈ S.basicOpen s → f.base ⁻¹' {f.base x} ⊆ closure {x} →
      letI := DCAG.ModuleStalkSpecialization.stalkModule F x
      Nonempty (Module.Basis (Fin r) (X.presheaf.stalk x) (F.presheaf.stalk x))) :
    ∃ ℐ : S.IdealSheafData,
      (ℐ.ideal ⟨⊤, isAffineOpen_top S⟩).FG ∧
      (ℐ.support : Set S) = (↑(S.basicOpen s))ᶜ ∧
      ∀ z : DCAG.Blowup.blowUp ℐ,
        ∃ (W : (Limits.pullback f (DCAG.Blowup.blowUpToBase ℐ)).Opens)
          (x : ↥(Limits.pullback f (DCAG.Blowup.blowUpToBase ℐ))),
          x ∈ W ∧ (pullback.snd f (DCAG.Blowup.blowUpToBase ℐ)).base x = z ∧
          Nonempty ((DCAG.StrictTransform.sheaf f (DCAG.Blowup.blowUpToBase ℐ)
            (DCAG.Blowup.exceptionalIdeal ℐ) F).restrict W.ι ≅
              SheafOfModules.free.{u} (ULift.{u} (Fin r))) := by
  have : IsAffine X := isAffine_of_isAffineHom f
  algebraize [(f.appLE ⊤ ⊤ le_top).hom]
  have hmap : algebraMap Γ(S, ⊤) Γ(X, ⊤) = f.appTop.hom :=
    congrArg (·.hom) (appLE_top f)
  have hflat : Module.Flat Γ(S, ⊤) Γ(X, ⊤) :=
    RingHom.flat_algebraMap_iff.mp (hmap ▸ f.flat_appTop)
  have := hf.1
  have : Algebra.FinitePresentation Γ(S, ⊤) Γ(X, ⊤) :=
    RingHom.finitePresentation_algebraMap.mp (hmap ▸ f.finitePresentation_appTop)
  have : Module.Finite Γ(X, ⊤) Γ(F, ⊤) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
  let : Module Γ(S, ⊤) Γ(F, ⊤) := Module.compHom _ (algebraMap Γ(S, ⊤) Γ(X, ⊤))
  have : IsScalarTower Γ(S, ⊤) Γ(X, ⊤) Γ(F, ⊤) := .of_algebraMap_smul fun _ _ ↦ rfl
  have hs : f ⁻¹ᵁ S.basicOpen s = X.basicOpen (algebraMap Γ(S, ⊤) Γ(X, ⊤) s) := by
    rw [Scheme.preimage_basicOpen_top f s, hmap]
  rw [hs] at hFU
  obtain ⟨J, hJ, hJs, h⟩ := exists_fg_ideal_forall_blowup_chart_exists_away_basis
    Γ(S, ⊤) Γ(X, ⊤) Γ(F, ⊤) s r (isGeometricallyIntegral_fiber f)
    (finitePresentation_localizedModule_of_restrict F _ hFU)
    (nonempty_free_localizedModule_of_stalk_rank f F s r hrank)
  have hJ' := DCAG.Coherent.ofIdealTop_ideal_top S J
  refine ⟨Scheme.IdealSheafData.ofIdealTop J, hJ'.symm ▸ hJ,
    support_ofIdealTop_eq_compl_basicOpen J s hJs, fun z ↦ ?_⟩
  obtain ⟨a, w, hw⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((DCAG.Blowup.iSup_opensRange_blowUpAffineChart (Scheme.IdealSheafData.ofIdealTop J)
      ⟨⊤, isAffineOpen_top S⟩).ge (show z ∈ _ from trivial))
  have : Fact ((a : Γ(S, ⊤)) ∈ (Scheme.IdealSheafData.ofIdealTop J).ideal
    ⟨⊤, isAffineOpen_top S⟩) := ⟨a.2⟩
  exact DCAG.Blowup.exists_restrict_iso_free_of_chart f _ ⟨⊤, isAffineOpen_top S⟩ le_top F r
    ⟨z, w, trivial, hw⟩ J hJ' hflat (isGeometricallyIntegral_fiber f) (h a (hJ'.le a.2))

end AlgebraicGeometry
