/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/AmpleProjOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjShared.RelevantCover
public import SchemeTheory.ConstructionsOfSchemes.ModuleTwistIso.Basic
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.AffineSectionBasis
public import SchemeTheory.PropertiesOfSchemes.PowerFamilyBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers

/-!
# Ample twists on quasi-compact open subschemes of `Proj`

Let `S` be a graded ring and `j : X ⟶ Proj(S)` an open immersion from a quasi-compact scheme.

## Main results

* `DCAG.AlgebraicGeometry.ProjAmpleTwist.exists_isAmple_pullback_twistingSheaf`: for some `d > 0`
  the module `j^* 𝒪(d)` is invertible and ample ([Stacks, Tag 01Q2]).
* `DCAG.AlgebraicGeometry.ProjAmpleTwist.isAmple_restrictedTwist`: on a quasi-compact open covered
  by standard opens of one positive degree `d`, the module `𝒪(d)` is ample.

## References

* [Stacks Project, Tag 01Q2](https://stacks.math.columbia.edu/tag/01Q2)
* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open RingedSpaceModuleAdjunction
open DCAG.Ample
open DCAG.AlgebraicGeometry.CommonDegreeTwist
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.RelativeVeryAmple

namespace DCAG.AlgebraicGeometry.ProjAmpleTwist

universe u w

/-! ### Invertibility and isomorphisms -/

/-- A module isomorphic to an invertible module is invertible. -/
theorem isInvertibleModule_of_iso {X : Scheme.{u}} {N N' : X.Modules}
    [IsInvertibleModule X N] (e : N ≅ N') : IsInvertibleModule X N' := by
  have : DCAG.SheafOfModules.IsInvertible X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) N :=
    ‹IsInvertibleModule X N›
  exact DCAG.SheafOfModules.isInvertible_of_iso X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) e

section Proj

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-! ### Twists of divisible degree -/

/-- Let `Y` be an open of `Proj(S)` covered by standard opens of degree `d`. The restriction of
`𝒪(c)` to `Y` is invertible when `d` divides `c` ([Stacks, Tag 01MW (2)]). -/
theorem isInvertibleModule_restrictedTwist (Y : (AlgebraicGeometry.Proj 𝒮).Opens)
    (C : AlgebraicGeometry.Proj.CommonDegreeCover 𝒮 Y) {c : ℤ} (n : ℤ)
    (hc : c = (C.degree : ℤ) * n) :
    IsInvertibleModule Y.toScheme (restrictedTwist 𝒮 Y c) := by
  subst hc
  exact isInvertible_restrict_twistingSheaf_mul_degree 𝒮 Y C n

/-- Let `Y` be an open of `Proj(S)` covered by standard opens of degree `d`. The multiplication map
`𝒪(dn) ⊗ 𝒪(dm) ⟶ 𝒪(dn + dm)` is an isomorphism over `Y` ([Stacks, Tag 01MU]). -/
theorem isIso_pullback_twistMultiplicationMap (Y : (AlgebraicGeometry.Proj 𝒮).Opens)
    (C : AlgebraicGeometry.Proj.CommonDegreeCover 𝒮 Y) (n m : ℤ) :
    IsIso ((modulePullback Y.ι.toLRSHom.toShHom).map
      (twistMultiplicationMap 𝒮 ((C.degree : ℤ) * n) ((C.degree : ℤ) * m))) := by
  have hgood : IsGoodOpen 𝒮 C.degree Y :=
    (GoodOpenClose.isGoodOpen_iff_le_whereInvertible 𝒮 C.degree Y).mpr
      (le_whereInvertible 𝒮 Y C)
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback Y.ι)
    (twistMultiplicationMap 𝒮 ((C.degree : ℤ) * n) ((C.degree : ℤ) * m))).mp (hgood.2 n m)

/-! ### Powers of the twist -/

section Powers

variable (Y : (AlgebraicGeometry.Proj 𝒮).Opens)
  (C : AlgebraicGeometry.Proj.CommonDegreeCover 𝒮 Y)
  [IsInvertibleModule Y.toScheme (restrictedTwist 𝒮 Y (C.degree : ℤ))]

/-- The power of exponent `k + 1` of `𝒪_Y(d)` is `𝒪_Y(d(k + 1))`. -/
private theorem nonempty_tensorPowModule_iso_aux : ∀ k : ℕ,
    Nonempty (tensorPowModule Y.toScheme (restrictedTwist 𝒮 Y (C.degree : ℤ))
        ((k + 1 : ℕ) : ℤ) ≅
      restrictedTwist 𝒮 Y ((C.degree : ℤ) * ((k + 1 : ℕ) : ℤ))) := by
  have tw {a b : ℤ} (h : a = b) : restrictedTwist 𝒮 Y a ≅ restrictedTwist 𝒮 Y b :=
    eqToIso (congrArg _ h)
  have one : tensorPowModule Y.toScheme (restrictedTwist 𝒮 Y (C.degree : ℤ)) 1 ≅
      restrictedTwist 𝒮 Y ((C.degree : ℤ) * 1) :=
    tensorPowModuleOneIso Y.toScheme (restrictedTwist 𝒮 Y (C.degree : ℤ)) ≪≫ tw (by ring)
  intro k
  induction k with
  | zero =>
      exact ⟨tensorPowModuleCongr Y.toScheme (restrictedTwist 𝒮 Y (C.degree : ℤ))
        (show ((0 + 1 : ℕ) : ℤ) = 1 from by norm_num) ≪≫ one ≪≫ tw (by push_cast; ring)⟩
  | succ k ih =>
      obtain ⟨e⟩ := ih
      have hmul := isIso_pullback_twistMultiplicationMap 𝒮 Y C ((k + 1 : ℕ) : ℤ) 1
      exact ⟨tensorPowModuleCongr Y.toScheme (restrictedTwist 𝒮 Y (C.degree : ℤ))
            (show ((k + 1 + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 from by push_cast; ring) ≪≫
          (tensorPowModuleAddIso Y.toScheme (restrictedTwist 𝒮 Y (C.degree : ℤ))
            ((k + 1 : ℕ) : ℤ) 1).symm ≪≫
          tensorModulesMapIso Y.toScheme e one ≪≫
          (pullbackTensorModulesIso Y.ι
            (twistingSheaf 𝒮 ((C.degree : ℤ) * ((k + 1 : ℕ) : ℤ)))
            (twistingSheaf 𝒮 ((C.degree : ℤ) * 1))).symm ≪≫
          @asIso _ _ _ _ _ hmul ≪≫ tw (by push_cast; ring)⟩

/-- The `n`-th power of `𝒪_Y(d)` is `𝒪_Y(nd)`, for `n ≥ 1`. -/
private theorem nonempty_tensorPowModule_iso (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (tensorPowModule Y.toScheme (restrictedTwist 𝒮 Y (C.degree : ℤ)) (n : ℤ) ≅
      restrictedTwist 𝒮 Y ((n * C.degree : ℕ) : ℤ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by lia⟩
  obtain ⟨e⟩ := nonempty_tensorPowModule_iso_aux 𝒮 Y C k
  exact ⟨e ≪≫ eqToIso (congrArg (restrictedTwist 𝒮 Y)
    (show (C.degree : ℤ) * ((k + 1 : ℕ) : ℤ) = (((k + 1) * C.degree : ℕ) : ℤ) from by
      push_cast; ring))⟩

/-- Let `Y` be a quasi-compact open of `Proj(S)` covered by standard opens of degree `d > 0`. Then
`𝒪_Y(d)` is ample. -/
theorem isAmple_restrictedTwist (hc : CompactSpace Y.toScheme) :
    IsAmple Y.toScheme (restrictedTwist 𝒮 Y (C.degree : ℤ)) := by
  refine (isAmple_iff Y.toScheme _).mpr ((isAmpleForPowers_iff Y.toScheme _).mpr ⟨hc, fun y ↦ ?_⟩)
  obtain ⟨V, ⟨n, hn, sV, hVaff, hVeq⟩, hyV, -⟩ :=
    Opens.isBasis_iff_nbhd.mp (isBasis_affineNonvanishing_restrictedTwist 𝒮 Y C)
      (show y ∈ (⊤ : Y.toScheme.Opens) from Opens.mem_top y)
  obtain ⟨e⟩ := nonempty_tensorPowModule_iso 𝒮 Y C n hn
  refine ⟨n, hn, e.inv.app ⊤ sV, V, ?_, hyV, hVaff⟩
  rw [hVeq]
  exact (nonvanishingLocus_congr e.symm sV).symm

end Powers

/-! ### Open immersions into `Proj` -/

/-- The pullback of `𝒪(c)` along an open immersion is the pullback of its restriction to the image.
-/
noncomputable def opensRangeTwistIso {X : Scheme.{u}} (j : X ⟶ AlgebraicGeometry.Proj 𝒮)
    [IsOpenImmersion j] (c : ℤ) :
    (modulePullback (Scheme.Hom.isoOpensRange j).hom.toLRSHom.toShHom).obj
        (restrictedTwist 𝒮 j.opensRange c) ≅
      (modulePullback j.toLRSHom.toShHom).obj (twistingSheaf 𝒮 c) :=
  (Scheme.Modules.pullbackComp (Scheme.Hom.isoOpensRange j).hom j.opensRange.ι).app
      (twistingSheaf 𝒮 c) ≪≫
    (Scheme.Modules.pullbackCongr (Scheme.Hom.isoOpensRange_hom_ι j)).app (twistingSheaf 𝒮 c)

/-- Let `S` be a graded ring and `j : X ⟶ Proj(S)` an open immersion from a quasi-compact scheme.
Then `j^* 𝒪(d)` is invertible and ample for some `d > 0` ([Stacks, Tag 01Q2]). -/
@[stacks 01Q2, ega "II 8.14.4" "invertible for some d"]
theorem exists_isAmple_pullback_twistingSheaf {X : Scheme.{u}} [CompactSpace X]
    (j : X ⟶ AlgebraicGeometry.Proj 𝒮) [IsOpenImmersion j] :
    ∃ d : ℕ, 0 < d ∧ ∃ h : IsInvertibleModule X
        ((modulePullback j.toLRSHom.toShHom).obj (twistingSheaf 𝒮 (d : ℤ))),
      @IsAmple X ((modulePullback j.toLRSHom.toShHom).obj (twistingSheaf 𝒮 (d : ℤ))) h := by
  classical
  have hcompact : IsCompact (j.opensRange : Set (AlgebraicGeometry.Proj 𝒮)) := by
    rw [← Scheme.Hom.image_top_eq_opensRange j]
    simpa using isCompact_univ.image j.continuous
  obtain ⟨d, hd, t, ht, hcover⟩ :=
    AlgebraicGeometry.Proj.exists_common_degree_finite_basicOpen_cover 𝒮 j.opensRange hcompact
  set C : AlgebraicGeometry.Proj.CommonDegreeCover 𝒮 j.opensRange :=
    ⟨d, hd, t, ht, hcover.symm⟩ with hC
  have hinvY : IsInvertibleModule (j.opensRange).toScheme
      (restrictedTwist 𝒮 j.opensRange (C.degree : ℤ)) :=
    isInvertibleModule_restrictedTwist 𝒮 j.opensRange C 1 (by ring)
  have hcY : CompactSpace (j.opensRange).toScheme := isCompact_iff_compactSpace.mp hcompact
  have hAmpleY : IsAmple (j.opensRange).toScheme
      (restrictedTwist 𝒮 j.opensRange (C.degree : ℤ)) :=
    isAmple_restrictedTwist 𝒮 j.opensRange C hcY
  have hAmpleX : IsAmple X
      ((modulePullback (Scheme.Hom.isoOpensRange j).hom.toLRSHom.toShHom).obj
        (restrictedTwist 𝒮 j.opensRange (C.degree : ℤ))) :=
    DCAG.SectionExtension.isAmple_pullbackModule (Scheme.Hom.isoOpensRange j).hom
      (restrictedTwist 𝒮 j.opensRange (C.degree : ℤ)) hAmpleY
      (Or.inr (Or.inl ⟨‹CompactSpace X›, inferInstance⟩))
  have hinvX : IsInvertibleModule X
      ((modulePullback j.toLRSHom.toShHom).obj (twistingSheaf 𝒮 (C.degree : ℤ))) :=
    isInvertibleModule_of_iso (opensRangeTwistIso 𝒮 j (C.degree : ℤ))
  exact ⟨C.degree, C.degree_pos, hinvX,
    (isAmple_congr _ _ (opensRangeTwistIso 𝒮 j (C.degree : ℤ))).mp hAmpleX⟩

end Proj

end DCAG.AlgebraicGeometry.ProjAmpleTwist
