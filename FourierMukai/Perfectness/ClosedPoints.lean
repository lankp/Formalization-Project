/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import FourierMukai.AlgebraicSpace.Points.ClosedPoints
public import FourierMukai.AlgebraicSpace.Points.DerivedFibreSupport
public import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
public import FourierMukai.ForStacks.Homology.Tor.DerivedFibreKernel
public import FourierMukai.Perfectness.FibreBounds
public import FourierMukai.Perfectness.Locality.FlatDescent
public import StacksFrontier.Algebra.Homology.PseudoCoherentNakayama
public import StacksFrontier.AlgebraicGeometry.Spaces.Decent.Sober
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatDimensionStagePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.AffinePseudoCoherentSections
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeDimensionFunction
public import StacksFrontier.AlgebraicGeometry.Spaces.SpectralPoints
public import StacksFrontier.Homology.Perfect.BaseChange
public import StacksFrontier.Homology.Perfect.Local
public import StacksFrontier.Homology.PseudoCoherent.Basic
public import StacksFrontier.Homology.Tor.DerivedExtensionLocalizationComp

/-!
# GL26 Lemma 3.9 over algebraic spaces, and the closed-point variants of Proposition 3.12

Guisado Villalgordo–Lank (GL26), §3:

* **Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`): for `X` quasi-compact
  quasi-separated, `p ∈ |X|` and `E ∈ D^b_qc(X)` pseudo-coherent, `Li^*E ∈ D^b_coh(k)` for
  some representative `i` of `p` iff `Lt^*E ∈ D^b_coh(L)` for every representative `t` of every
  generalization of `p` (`exists_dbCoh_pull_iff_forall_generalization`; the proof is steps 1–7 in
  its docstring);
* **Proposition 3.12** (`prop:perfectness`), the closed-point variants ⇒ (1)
  (`prop:perfectness4_some_closed`, `prop:perfectness4_any_closed` ⇒ `prop:perfectness1`):
  `perf_of_fibreBoundedSomeClosed`, `perf_of_fibreBoundedClosed`,
  through GL26 Remark 3.11 (`rmk:topological_fact_for_stacks`,
  `FourierMukai.AlgebraicSpace.exists_isClosedPt_mem_closure`,
  `FourierMukai/AlgebraicSpace/Points/ClosedPoints.lean`);
* non-vacuity: `FourierMukai.Examples.exists_dbCoh_pull_iff_forall_generalization_nonVacuity`.

The algebra of steps 4–6 (Stacks 068W at a prime, base change of perfect complexes) is in the
section `Algebra`; the comparison of derived fibres with the derived sections of an affine chart is
`AlgebraicSpace.isZero_pull_chartRepresentative_iff`, read degree by degree
(`isZero_homology_pull_chartRepresentative_iff`).

## Main results

* `isZero_extendScalars_iff_of_bijective`: Extension of scalars along a bijective ring map reflects
  zero modules.
* `isZero_homology_of_flat`: The cohomology of a derived extension of scalars along a flat map
  vanishes where the cohomology of the object does.
* `isZero_homology_comp_ringEquiv`: The vanishing of `Hⁿ(K ⊗ᴸ_R k)` does not change under a ring
  isomorphism `k ≃ k'`.
* `isBounded_of_isPerfect`: A perfect object of `D(R)` is cohomologically bounded.
* `isPerfect_localization_of_fibre`: Stacks 068W at a prime.
* `isBounded_fibre_of_isPerfect_localization`: If `K ⊗ᴸ_R R_𝔲` is perfect and `𝔳 ⊆ 𝔲`, the derived
  fibre of `K` at `𝔳` is bounded.
* `isZero_homology_pull_chartRepresentative_iff`: The cohomology of the derived fibre at the residue
  field point of a chart vanishes where that of `K ⊗ᴸ_R κ(𝔮)` does.
* `isBounded_pull_chartRepresentative_iff`, `dbCoh_pull_chartRepresentative_iff`: the derived fibre
  at a residue field point is bounded, or in `D^b_coh`, if and only if `RΓ(U, u^*E) ⊗ᴸ_R κ(𝔮)` is
  bounded.
* `dbCoh_pull_chartRepresentative_of_le`: On an affine chart, the derived fibre at a generalization
  of `u` is in `D^b_coh` if the one at `u` is (used for [GL26, Lemma 3.9]).
* `isPseudoCoherent_chartSections`: `RΓ(U, u^*E)` is pseudo-coherent when `E` is.
* `isZero_homology_chartSections`: `Hⁿ(RΓ(U, u^*E)) = 0` where `Hⁿ(E) = 0`.
* `exists_chart_generalization`: Points of a chart over a generalization (Stacks 03JX, 03K2).
* `exists_dbCoh_pull_iff_forall_generalization`: Lemma 3.9
  (`lem:pullback_is_perfect_iff_closed_pt`).
* `perf_of_fibreBoundedSomeClosed`: Proposition 3.12, closed-point variant ⇒ (1)
  (`prop:perfectness4_some_closed` ⇒ `prop:perfectness1`).
* `perf_of_fibreBoundedClosed`: Proposition 3.12, the other closed-point variant ⇒ (1)
  (`prop:perfectness4_any_closed` ⇒ `prop:perfectness1`).

## References

* [GL26] Lemma 3.9, Remark 3.11.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03I7, 03JX, 03K2, 068W, 08H4.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.Perfectness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-! ### Algebra -/

section Algebra

open CochainComplex.DerivedExtensionScalars

variable {R : Type u} [CommRing R]

/-- Extension of scalars along a bijective ring map reflects zero modules. -/
theorem isZero_extendScalars_iff_of_bijective {T : Type u} [CommRing T] (f : R →+* T)
    (hf : Function.Bijective f) (M : ModuleCat.{u} R) :
    IsZero ((ModuleCat.extendScalars.{u, u, u} f).obj M) ↔ IsZero M := by
  let _ := f.toAlgebra
  have : Module.FaithfullyFlat R T := RingHom.FaithfullyFlat.of_bijective hf
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R T

/-- The cohomology of a derived extension of scalars along a flat map vanishes where the
cohomology of the object does. -/
theorem isZero_homology_of_flat {T : Type u} [CommRing T] (f : R →+* T) (hf : f.Flat)
    (K : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) n).obj
      ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj K)) :=
  ((ModuleCat.extendScalars.{u, u, u} f).map_isZero h).of_iso
    ((RingTheory.TorIndependence.flatDerivedHomologyIso f hf n).app K)

/-- **Cohomology across a ring isomorphism.**  For `e` a ring isomorphism,
`Hⁿ(K ⊗ᴸ_R k') = 0` along `e ∘ a` iff `Hⁿ(K ⊗ᴸ_R k) = 0` along `a`. -/
theorem isZero_homology_comp_ringEquiv {k k' : Type u} [CommRing k] [CommRing k']
    (a : R →+* k) (e : k ≃+* k') (K : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} k') n).obj
        ((totalDerivedExtensionScalars.{u, u, u} (e.toRingHom.comp a)).functor.obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) n).obj
        ((totalDerivedExtensionScalars.{u, u, u} a).functor.obj K)) := by
  let N := (totalDerivedExtensionScalars.{u, u, u} a).functor.obj K
  have e₁ := (DerivedCategory.homologyFunctor (ModuleCat.{u} k') n).mapIso
    ((totalDerivedExtensionScalarsComp.{u, u} a e.toRingHom).app K).symm
  have e₂ := (RingTheory.TorIndependence.flatDerivedHomologyIso e.toRingHom
    (RingHom.Flat.of_bijective e.bijective) n).app N
  exact e₁.isZero_iff.trans (e₂.isZero_iff.trans
    (isZero_extendScalars_iff_of_bijective _ e.bijective _))

/-- A perfect object of `D(R)` is cohomologically bounded. -/
theorem isBounded_of_isPerfect {K : DerivedCategory (ModuleCat.{u} R)}
    (hK : StacksDraft.Perfect.IsPerfect K) : DerivedCategoryB.IsBounded K := by
  obtain ⟨P, a, b, ha, hb, -, -, ⟨e⟩⟩ := hK
  have hge : (DerivedCategory.Q.obj P).IsGE a := inferInstance
  have hle : (DerivedCategory.Q.obj P).IsLE b := inferInstance
  exact ⟨⟨a, fun n hn ↦ (DerivedCategory.isZero_of_isGE _ a n hn).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e)⟩,
    ⟨b, fun n hn ↦ (DerivedCategory.isZero_of_isLE _ b n hn).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e)⟩⟩

/-- **Stacks 068W at a prime** (used for [GL26, Lemma 3.9]): for `K ∈ D(R)` pseudo-coherent and
bounded below, if the derived fibre `K ⊗ᴸ_R κ(𝔮)` has no cohomology in low degrees, the stalk
`K ⊗ᴸ_R R_𝔮` is perfect.  This is AxiomMath's
`StacksDraft.Perfect.isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria`
for the local ring `R_𝔮`, whose maximal ideal `𝔪` is the only one; its fibre there vanishes in the
degrees in which the fibre of `K` at `𝔮` does, the kernel of `R ⟶ κ(𝔪)` being `𝔮`. -/
theorem isPerfect_localization_of_fibre (K : DerivedCategory (ModuleCat.{u} R))
    (hK : StacksDraft.PseudoCoherence.IsPseudoCoherent K) (q : Ideal R) [q.IsPrime]
    (hge : ∃ b : ℤ, ∀ n : ℤ, n < b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj K))
    (h : ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} q.ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R q.ResidueField)).functor.obj K))) :
    StacksDraft.Perfect.IsPerfect ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (Localization.AtPrime q))).functor.obj K) := by
  classical
  let Rq := Localization.AtPrime q
  let Kq := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R Rq)).functor.obj K
  have hKq : StacksDraft.PseudoCoherence.IsPseudoCoherent Kq :=
    StacksDraft.PseudoCoherence.isPseudoCoherent_totalDerivedExtensionScalars_obj
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap R Rq)) hK
  have hflat : (algebraMap R Rq).Flat :=
    RingHom.flat_algebraMap_iff.2 (IsLocalization.flat Rq q.primeCompl)
  obtain ⟨b, hb⟩ := hge
  have hKqge : ∃ c : ℤ, Kq.IsGE c := ⟨b, (DerivedCategory.isGE_iff Kq b).2 fun i hi ↦
    isZero_homology_of_flat _ hflat K i (hb i hi)⟩
  obtain ⟨a, ha⟩ := h
  have hmax : ∀ m : MaximalSpectrum Rq, ∃ a : ℤ, ∀ i : ℤ, i < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} m.asIdeal.ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap Rq m.asIdeal.ResidueField)).functor.obj
          Kq)) := by
    intro m
    refine ⟨a, fun i hi ↦ ?_⟩
    -- the map `R → κ(𝔪)` has kernel `𝔮`
    have hker : RingHom.ker ((algebraMap Rq m.asIdeal.ResidueField).comp (algebraMap R Rq)) =
        q := by
      rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField,
        IsLocalRing.eq_maximalIdeal m.isMaximal]
      simpa [Rq] using Localization.AtPrime.under_maximalIdeal (I := q)
    exact ((isZero_homology_totalDerivedExtensionScalars_iff_of_ker_eq (Field.toIsField _) _ q hker
      K i).2 (ha i hi)).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso
        ((totalDerivedExtensionScalarsComp.{u, u} (algebraMap R Rq) _).app K))
  obtain ⟨-, hPM, -, hMF, hbdd⟩ := open StacksDraft.Perfect in
    isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria.{u, u} Kq hKq
  exact (hbdd hKqge).2 (hPM.2 (hMF.2 hmax))

/-- **The derived fibre at a generalization is bounded.**  If `K ⊗ᴸ_R R_𝔲` is perfect and `𝔳 ⊆ 𝔲`,
then `K ⊗ᴸ_R R_𝔳 = (K ⊗ᴸ_R R_𝔲) ⊗ᴸ_{R_𝔲} R_𝔳` is perfect, so is its fibre `K ⊗ᴸ_R κ(𝔳)`, and that
fibre is bounded. -/
theorem isBounded_fibre_of_isPerfect_localization (K : DerivedCategory (ModuleCat.{u} R))
    (pu pv : Ideal R) [pu.IsPrime] [pv.IsPrime] (hle : pv ≤ pu)
    (hu : StacksDraft.Perfect.IsPerfect ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (Localization.AtPrime pu))).functor.obj K)) :
    DerivedCategoryB.IsBounded ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R pv.ResidueField)).functor.obj K) := by
  let Ru := Localization.AtPrime pu
  let Rv := Localization.AtPrime pv
  have hc : pu.primeCompl ≤ pv.primeCompl.comap (RingHom.id R) := fun x hx hxv ↦ hx (hle hxv)
  let σ : Ru →+* Rv := IsLocalization.map Rv (RingHom.id R) hc
  have hσ : σ.comp (algebraMap R Ru) = algebraMap R Rv := IsLocalization.map_comp hc
  let Ku := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R Ru)).functor.obj K
  -- step 5: `K ⊗ᴸ R_𝔳` is perfect
  have hv : StacksDraft.Perfect.IsPerfect
      ((totalDerivedExtensionScalars.{u, u, u} σ).functor.obj Ku) :=
    StacksDraft.Perfect.isPerfect_derivedExtensionScalars.{u, u, u} σ Ku hu
  -- step 6: its fibre at `𝔳` is perfect, hence bounded
  let τ := algebraMap Rv pv.ResidueField
  have hκ : StacksDraft.Perfect.IsPerfect ((totalDerivedExtensionScalars.{u, u, u} τ).functor.obj
      ((totalDerivedExtensionScalars.{u, u, u} σ).functor.obj Ku)) :=
    StacksDraft.Perfect.isPerfect_derivedExtensionScalars.{u, u, u} τ _ hv
  have hring : τ.comp (σ.comp (algebraMap R Ru)) = algebraMap R pv.ResidueField := by
    rw [hσ]
    exact (IsScalarTower.algebraMap_eq R Rv pv.ResidueField).symm
  let e : (totalDerivedExtensionScalars.{u, u, u} τ).functor.obj
        ((totalDerivedExtensionScalars.{u, u, u} σ).functor.obj Ku) ≅
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap R pv.ResidueField)).functor.obj K :=
    (totalDerivedExtensionScalars.{u, u, u} τ).functor.mapIso
        ((totalDerivedExtensionScalarsComp.{u, u} (algebraMap R Ru) σ).app K) ≪≫
      (totalDerivedExtensionScalarsComp.{u, u} (σ.comp (algebraMap R Ru)) τ).app K ≪≫
      (eqToIso (congrArg (fun φ ↦ (totalDerivedExtensionScalars.{u, u, u} φ).functor)
        hring)).app K
  exact DerivedCategoryB.isBounded_of_iso e (isBounded_of_isPerfect hκ)

end Algebra

/-! ### The derived fibre at the residue field point, degree by degree -/

section Fibre

open CochainComplex.DerivedExtensionScalars FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]
  (z : chartScheme U)

/-- For an affine chart `U`, `z ∈ U` with prime `𝔮` and `K ∈ D(Γ(U, 𝒪))`, the object on
`Spec κ(𝔮)` associated with the derived base change of `K` has `Hⁿ = 0` if and only if
`Hⁿ(K ⊗ᴸ_R κ(𝔮)) = 0`. -/
theorem isZero_homology_representedAffineDerivedAssociated_extension_iff
    (K : DerivedCategory (ModuleCat.{u} Γ(chartScheme U, ⊤))) (n : ℤ) :
    haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
      ‹IsAffine (chartScheme U)›
    haveI : IsAffine ((BigFppfOver.toScheme B S hS).obj (Opposite.unop (Opposite.op
        (Over.mk (⟨(chartResiduePoint U z).toBase⟩ :
          B.obj (chartResiduePoint U z).contained ⟶ B.obj hS))))) :=
      inferInstanceAs (IsAffine (Spec (.of (chartResidueField U z))))
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((representedAffineDerivedAssociated B S hS (Opposite.unop (Opposite.op
          (Over.mk (⟨(chartResiduePoint U z).toBase⟩ :
            B.obj (chartResiduePoint U z).contained ⟶ B.obj hS))))).obj
          ((representedAffineDerivedExtension B S hS (chartResiduePoint U z).value).functor.obj
            K))) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (chartResidueField U z)) n).obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))).functor.obj K)) := by
  have hT : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
    ‹IsAffine (chartScheme U)›
  let r := chartResiduePoint U z
  have hκ : IsAffine ((BigFppfOver.toScheme B S hS).obj (Opposite.unop (Opposite.op
      (Over.mk (⟨r.toBase⟩ : B.obj r.contained ⟶ B.obj hS))))) :=
    inferInstanceAs (IsAffine (Spec (.of (chartResidueField U z))))
  have e := ((representedAffineAssociated B S hS _).mapDerivedCategoryHomologyIso n).app
    ((representedAffineDerivedExtension B S hS r.value).functor.obj K)
  refine (e.isZero_iff).trans ((isZero_representedAffineAssociated_obj_iff B S hS
    (Opposite.unop (Opposite.op (Over.mk (⟨r.toBase⟩ : B.obj r.contained ⟶ B.obj hS))))
    ((DerivedCategory.homologyFunctor _ n).obj
      ((representedAffineDerivedExtension B S hS r.value).functor.obj K))).trans ?_)
  have hψ : (representedAffineCommRingCatHom B S hS r.value).hom =
      (Scheme.ΓSpecIso (.of (chartResidueField U z))).commRingCatIsoToRingEquiv.symm.toRingHom.comp
        (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z)) :=
    congrArg CommRingCat.Hom.hom (chartResidueMap_appTop U z)
  exact (congrArg (fun φ ↦ IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj K))) hψ).to_iff.trans
    (isZero_homology_comp_ringEquiv _ _ _ n)

/-- **The cohomology of the derived fibre at the residue field point.**  For `E ∈ D_qc(X)`, an
affine chart `U` and `z ∈ U` with prime `𝔮`, `Hⁿ(Lx^*E) = 0` at the residue field point
`x : Spec κ(𝔮) ⟶ U ⟶ X` iff `Hⁿ(RΓ(U, u^*E) ⊗ᴸ_R κ(𝔮)) = 0` (the chain of
`AlgebraicSpace.isZero_pull_chartRepresentative_iff`, read in degree `n`). -/
theorem isZero_homology_pull_chartRepresentative_iff (E : AlgebraicSpace.D B S hS X)
    (hE : AlgebraicSpace.Dqc X E) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((AlgebraicSpace.pull (chartRepresentative U z).hom).obj E)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (chartResidueField U z)) n).obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))).functor.obj
            (AlgebraicSpace.chartSections U E))) := by
  obtain ⟨e⟩ := nonempty_pull_chartRepresentative_iso U z E hE
  exact (((DerivedCategory.homologyFunctor _ n).mapIso e).isZero_iff).trans
    (isZero_homology_representedAffineDerivedAssociated_extension_iff U z _ n)

/-- For `E ∈ D_qc(X)`, an affine chart `U` and `z ∈ U` with prime `𝔮`, the derived fibre `Lx^*E` at
the residue field point `x : Spec κ(𝔮) ⟶ U ⟶ X` is bounded if and only if `RΓ(U, u^*E) ⊗ᴸ_R κ(𝔮)`
is. -/
theorem isBounded_pull_chartRepresentative_iff (E : AlgebraicSpace.D B S hS X)
    (hE : AlgebraicSpace.Dqc X E) :
    DerivedCategoryB.IsBounded ((AlgebraicSpace.pull (chartRepresentative U z).hom).obj E) ↔
      DerivedCategoryB.IsBounded ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))).functor.obj
          (AlgebraicSpace.chartSections U E)) := by
  have h (n : ℤ) := isZero_homology_pull_chartRepresentative_iff U z E hE n
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, fun n hn ↦ (h n).1 (ha n hn)⟩, ⟨b, fun n hn ↦ (h n).1 (hb n hn)⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, fun n hn ↦ (h n).2 (ha n hn)⟩, ⟨b, fun n hn ↦ (h n).2 (hb n hn)⟩⟩

/-- `RΓ(U, u^*E)` is pseudo-coherent when `E` is (AxiomMath's
`isPseudoCoherentFrom_smallEtaleDerivedModulePullback_general`, Stacks 08H4, and
`isPseudoCoherentFrom_representedAffineDerivedSections_obj`). -/
theorem isPseudoCoherent_chartSections (E : AlgebraicSpace.D B S hS X) (hE : AlgebraicSpace.Dqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) :
    StacksDraft.PseudoCoherence.IsPseudoCoherent (AlgebraicSpace.chartSections U E) := by
  have hT : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
    ‹IsAffine (chartScheme U)›
  let ι := representedChartToSpace X U
  have hι := isEtale_representedChartToSpace X U
  let e₁ : (AlgebraicSpace.pull ι).obj E ≅ _ :=
    (smallEtaleDerivedModulePullbackIsoEtale B S hS ι hι).app E
  have hLq := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS ι E hE
  have h' : StacksDraft.PseudoCoherence.IsPseudoCoherent
      ((representedAffineDerivedSections B S hS ((SmallEtale.toOver B S hS X.1).obj U)).obj
        ((AlgebraicSpace.pull ι).obj E)) := by
    rw [StacksDraft.PseudoCoherence.pseudoCoherent_iff_all]
    intro m
    obtain ⟨L, hL, eL⟩ := hpc
    exact isPseudoCoherentFrom_representedAffineDerivedSections_obj B S hS _ _ hLq m
      (isPseudoCoherentFrom_smallEtaleDerivedModulePullback_general ι E m ⟨L, hL m, eL⟩)
  obtain ⟨P, hP, ⟨eP⟩⟩ := h'
  exact ⟨P, hP, ⟨eP ≪≫ (representedAffineDerivedSections B S hS _).mapIso e₁⟩⟩

/-- `Hⁿ(RΓ(U, u^*E)) = 0` where `Hⁿ(E) = 0`. -/
theorem isZero_homology_chartSections (E : AlgebraicSpace.D B S hS X) (hE : AlgebraicSpace.Dqc X E)
    (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(chartScheme U, ⊤)) n).obj
      (AlgebraicSpace.chartSections U E)) :=
  (sectionsHomologyIso X U ‹IsAffine (chartScheme U)› E hE n).isZero_iff.2
    ((PresheafOfModules.evaluation _ (op U)).map_isZero ((SheafOfModules.forget _).map_isZero h))

end Fibre

/-! ### Specializations on an étale chart -/

section Specialize

open FourierMukai.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]

/-- **Points of a chart over a generalization** (Stacks 03JX, 03K2): on a quasi-separated `X`, if
`q ⤳ p` and `z` is a point of an affine étale chart `U` over `p`, there is a point `z'` of `U` over
`q` whose prime is contained in that of `z` (`z'` is a generalization of `z`).  AxiomMath's
`generalizingMap_pointsMap_of_isDecentSpace` (a quasi-separated space is decent,
`isDecentSpace_of_isAbsolutelyQuasiSeparated`, Stacks 03I7). -/
theorem exists_chart_generalization
    (hXqs : IsQuasiSeparatedSpace X) (z : chartScheme U)
    (q : FourierMukai.AlgebraicSpace.Pts X)
    (hq : q ⤳ pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom
      ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z)) :
    ∃ z' : chartScheme U,
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom
        ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z') = q ∧
      AlgebraicSpace.chartPrime U z' ≤ AlgebraicSpace.chartPrime U z := by
  let T := (SmallEtale.toOver B S hS X.1).obj U
  have hdec := isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hXqs
  have hg := generalizingMap_pointsMap_of_isDecentSpace B S hS X.1 X.2 hdec T U.obj.hom U.property
  obtain ⟨w', hw', hgw'⟩ := hg hq
  refine ⟨pointsEquivScheme B S hS T w', by rw [Equiv.symm_apply_apply]; exact hgw', ?_⟩
  have h1 : pointsEquivScheme B S hS T w' ⤳ z := by
    have := hw'.map (schemePointsHomeomorph B S hS T).continuous
    rwa [schemePointsHomeomorph_apply, schemePointsHomeomorph_apply,
      pointsToScheme_pointsEquivScheme_symm] at this
  exact (chartPrime_le_iff U).2 h1

end Specialize

/-! ### Lemma 3.9 -/

section Main

open CochainComplex.DerivedExtensionScalars ZeroObject FourierMukai.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For `E ∈ D_qc(X)` pseudo-coherent, an affine chart `U` and `z ∈ U` with prime `𝔮`,
`Lx^*E ∈ D^b_coh(κ(𝔮))` at the residue field point `x : Spec κ(𝔮) ⟶ U ⟶ X` if and only if
`RΓ(U, u^*E) ⊗ᴸ_R κ(𝔮)` is bounded. -/
theorem dbCoh_pull_chartRepresentative_iff {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1)
    [IsAffine (chartScheme U)] (z : chartScheme U) (E : D B S hS X) (hE : AlgebraicSpace.Dqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) :
    DbCoh _ ((pull (chartRepresentative U z).hom).obj E) ↔
      DerivedCategoryB.IsBounded ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap Γ(chartScheme U, ⊤) (chartResidueField U z))).functor.obj
          (AlgebraicSpace.chartSections U E)) :=
  (dbCoh_pull_iff_isBounded _ E hpc).trans (isBounded_pull_chartRepresentative_iff U z E hE)

/-- **The derived fibre at a generalization, on an affine étale chart** (used for
[GL26, Lemma 3.9]): let `E ∈ D^b_qc(X)` be pseudo-coherent, let `U` be an affine chart and let
`v ∈ U` be a generalization of `u ∈ U`.  If `Lx_u^*E ∈ D^b_coh(κ(u))` at the residue field point of
`u`, then `Lx_v^*E ∈ D^b_coh(κ(v))` at that of `v`. -/
theorem dbCoh_pull_chartRepresentative_of_le {X : AlgebraicSpaces B S hS}
    (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)] {zu zv : chartScheme U}
    (hle : AlgebraicSpace.chartPrime U zv ≤ AlgebraicSpace.chartPrime U zu) (E : D B S hS X)
    (hE : Dbqc X E) (hpc : AlgebraicSpace.IsPseudoCoherent X E)
    (h : DbCoh _ ((pull (chartRepresentative U zu).hom).obj E)) :
    DbCoh _ ((pull (chartRepresentative U zv).hom).obj E) := by
  -- step 3: the fibre of `K` at `u` is bounded
  have hbu := ((dbCoh_pull_chartRepresentative_iff U zu E hE.2 hpc).1 h).1
  -- step 4: `K ⊗ᴸ R_u` is perfect (068W)
  obtain ⟨b, hb⟩ := hE.1.1
  have hperf := isPerfect_localization_of_fibre _ (isPseudoCoherent_chartSections U E hE.2 hpc)
    (AlgebraicSpace.chartPrime U zu)
    ⟨b, fun n hn ↦ isZero_homology_chartSections U E hE.2 n (hb n hn)⟩ hbu
  -- steps 5 and 6: the fibre of `K` at `v` is bounded
  exact (dbCoh_pull_chartRepresentative_iff U zv E hE.2 hpc).2
    (isBounded_fibre_of_isPerfect_localization _ _ _ hle hperf)

/-- **Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`), as stated: let `X` be a quasi-compact
quasi-separated algebraic space, `p ∈ |X|` and `E ∈ D^b_qc(X)` pseudo-coherent.  Then the following
are equivalent:
1. `Li^*E ∈ D^b_coh(k)` for some representative `i : Spec k ⟶ X` of `p`;
2. `Lt^*E ∈ D^b_coh(L)` for every representative `t : Spec L ⟶ X` of every generalization `q`
   of `p` (`p ∈ closure {q}`).

Proof (steps 1–7):
1. an étale presentation `s : U = Spec R ⟶ X` (AxiomMath's
   `exists_specFppfOver_surjective_etale_chart`, `X` quasi-compact) and `u ∈ U` over `p`;
2. `v ∈ U` over `q` with `v` a generalization of `u` (`exists_chart_generalization`, Stacks
   03JX, 03K2, `X` decent);
3. by Lemma 3.8, `Lx_u^*E ∈ D^b_coh(κ(u))` at the residue field point `x_u` of `u` (GL26's
   `s ∘ s_u ∘ i_u`, which is the canonical `Spec κ(u) ⟶ U ⟶ X`), so the fibre
   `K ⊗ᴸ_R κ(u)` of `K = RΓ(U, s^*E)` is bounded (`isZero_homology_pull_chartRepresentative_iff`);
4. `K ⊗ᴸ_R R_u = L(s ∘ s_u)^*E` on `Spec 𝒪_{U,u}` is perfect (Stacks 068W:
   `isPerfect_localization_of_fibre`; `K` is pseudo-coherent and bounded below);
5. so is `K ⊗ᴸ_R R_v`, the pullback along `σ : Spec 𝒪_{U,v} ⟶ Spec 𝒪_{U,u}`;
6. so its fibre `K ⊗ᴸ_R κ(v)`, i.e. `Lx_v^*E` at the residue field point of `v`, is perfect,
   hence bounded (`isBounded_fibre_of_isPerfect_localization`), and `Lx_v^*E ∈ D^b_coh(κ(v))`;
7. `x_v` represents `q`, so Lemma 3.8 gives (2) for every representative of `q`.

In steps 4–6 the derived pullbacks to `Spec 𝒪_{U,u}`, `Spec 𝒪_{U,v}` and `Spec κ(v)` are the derived
base changes along the rings `R → R_u → R_v → κ(v)` of the chart.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space. Let $p\in |X|$. For
any $E\in D^b_{\operatorname{qc}}(X)$ pseudocoherent, the following are equivalent: (1)
$\mathbf{L}i^\ast E\in D^b_{\operatorname{coh}}(k)$ for some $i\colon \operatorname{Spec}(k) \to X$
that represents $p$ (2) $\mathbf{L}t^\ast E\in D^b_{\operatorname{coh}}(L)$ for any $t\colon
\operatorname{Spec}(L) \to X$ that represents a $q\in |X|$ which is a generalization of $p$ (i.e.\
$p\in \overline{\{q\}}$). -/
@[paper GL26 "lem:pullback_is_perfect_iff_closed_pt"]
theorem exists_dbCoh_pull_iff_forall_generalization {X :
    AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (p : Pts X) (E : D B S hS X) (hE : Dbqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) :
    (∃ i : Representative X, i.Represents p ∧ DbCoh i.space ((pull i.hom).obj E)) ↔
      ∀ q : Pts X, p ∈ closure ({q} : Set (Pts X)) → ∀ t : Representative X, t.Represents q →
        DbCoh t.space ((pull t.hom).obj E) := by
  constructor
  · intro h1 q hq t ht
    -- step 1: an étale presentation by an affine scheme, and `u` over `p`
    obtain ⟨A, _, hA, gA, φ, hφe, hφs⟩ :=
      exists_specFppfOver_surjective_etale_chart B S hS X hXqc
    let U : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk φ.hom, isEtaleChart_of_isEtale B S hS
        φ.hom hφe⟩
    have : IsAffine (chartScheme U) := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
    let T := (SmallEtale.toOver B S hS X.1).obj U
    obtain ⟨w, hw⟩ := hφs p
    let zu := pointsEquivScheme B S hS T w
    have hzu : pointsMap B S hS (yoneda.obj T) U.obj.hom
        ((pointsEquivScheme B S hS T).symm zu) = p :=
      (congrArg _ (Equiv.symm_apply_apply _ w)).trans hw
    -- step 2: `v` over `q`, a generalization of `u`
    obtain ⟨zv, hzv, hle⟩ := exists_chart_generalization U hXqs zu q
      (hzu.symm ▸ specializes_iff_mem_closure.2 hq)
    -- step 3: Lemma 3.8 at `u`
    have hxu : DbCoh _ ((pull (chartRepresentative U zu).hom).obj E) :=
      (exists_dbCoh_pull_iff_forall_dbCoh_pull p E hpc).1 h1 _
        (hzu ▸ chartRepresentative_represents U zu)
    -- steps 3 to 6: from `u` to `v` on the chart
    have hdv := dbCoh_pull_chartRepresentative_of_le U hle E hE hpc hxu
    -- step 7: Lemma 3.8 at `q`
    exact (exists_dbCoh_pull_iff_forall_dbCoh_pull q E hpc).1 ⟨_, by
      rw [← hzv]
      exact chartRepresentative_represents U zv, hdv⟩ t ht
  · intro h
    obtain ⟨i, hi⟩ := FourierMukai.AlgebraicSpace.Representative.exists_represents p
    exact ⟨i, hi, h p (subset_closure rfl) i hi⟩

/-- **Proposition 3.12, closed-point variant ⇒ (1)** (`prop:perfectness4_some_closed` ⇒
`prop:perfectness1`): for `X` quasi-compact quasi-separated and `E ∈ D^b_qc(X)` pseudo-coherent, if
every closed point has a representative `i` with `Li^*E ∈ D^b_qc(Spec k)`, then `E` is perfect.
Every point `q` is a generalization of a closed point `p`
(`AlgebraicSpace.exists_isClosedPt_mem_closure`), so Lemma 3.9 at `p` bounds the derived fibres at
`q`, and
(4) ⇒ (1) concludes (`perf_of_fibreBounded`). -/
theorem perf_of_fibreBoundedSomeClosed
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E)
    (h : FibreBoundedSomeClosed X E) : AlgebraicSpace.Perf X E :=
        by
  refine perf_of_fibreBounded hXqc hE hpc fun x ↦ ?_
  obtain ⟨p, hp, hpq⟩ := FourierMukai.AlgebraicSpace.exists_isClosedPt_mem_closure hXqc hXqs
    x.point
  obtain ⟨i, hi, hib⟩ := h p hp
  have hic : DbCoh i.space ((pull i.hom).obj E) :=
    ⟨hib, AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback i.hom E hpc⟩
  exact ((exists_dbCoh_pull_iff_forall_generalization hXqc hXqs p E hE hpc).1 ⟨i, hi, hic⟩
      x.point hpq x
    rfl).1

/-- **Proposition 3.12, the other closed-point variant ⇒ (1)** (`prop:perfectness4_any_closed` ⇒
`prop:perfectness1`): if every representative of every closed point has a bounded derived fibre, `E`
is perfect (via `fibreBoundedSomeClosed_of_fibreBoundedClosed`). -/
theorem perf_of_fibreBoundedClosed
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) (h : FibreBoundedClosed X E) : AlgebraicSpace.Perf X
      E :=
  perf_of_fibreBoundedSomeClosed hXqc hXqs hE hpc
    (fibreBoundedSomeClosed_of_fibreBoundedClosed h)

end Main

end FourierMukai.Perfectness
