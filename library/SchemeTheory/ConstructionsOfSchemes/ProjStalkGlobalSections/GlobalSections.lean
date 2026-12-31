/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjStalkGlobalSections/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.Stalk

/-!
# Elements of degree zero as global sections on `Proj`

Let `S` be a nonnegatively graded ring and `M` a `ℤ`-graded `S`-module. An element of `S` of degree
zero defines a global function on `Proj(S)`, and an element `m` of `M` of degree zero defines the
global section `m / 1` of `M̃`. The second map is linear over the first.

## Main definitions

* `degreeZeroRingToGlobalSections`: the homomorphism from the degree-zero part of `S` to the global
  functions on `Proj(S)`; the image of `a` has value `a / 1` at every point.
* `degreeZeroToGlobalSections`: the linear map from the degree-zero part of `M` to the global
  sections of `M̃`, `m ↦ m / 1`.

## Main results

* `degreeZeroRingToGlobalSections_basicOpen`: the restriction to `D₊(f)` of the global function of
  `a` is `a / 1` in `S₍f₎`.
* `degreeZeroToGlobalSections_basicOpen`: the restriction to `D₊(f)` of the global section of an
  element `m` of degree zero is the fraction `m / f ^ 0`.
* `degreeZeroRingToGlobalSections_stalk`: the germ at `x` of the global function of `a` is `a / 1`
  in `S₍p₎`.
* `degreeZeroToGlobalSections_stalk`: the germ at `x` of the global section of an element `m` of
  degree zero is `m / 1` in `M₍p₎`.

## References

* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat DirectSum
open AlgebraicGeometry
open DCAG.GradedLocalization

namespace DCAG.AlgebraicGeometry.ProjStalkGlobalSections

universe u v w t

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

section Ring

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S]
  [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The map between localizations at `P ≤ Q` sends the image of an element of degree zero to its
image. -/
private lemma fromZero_mapId {P Q : Submonoid S} (h : P ≤ Q) (a : 𝒮 0) :
    HomogeneousLocalization.mapId 𝒮 h (HomogeneousLocalization.fromZeroRingHom 𝒮 P a) =
      HomogeneousLocalization.fromZeroRingHom 𝒮 Q a := by
  apply Quotient.sound'
  rfl

/-- Transport of a section along an equality of opens does not change its values. -/
private lemma castSection_apply {U V : Opens (ProjectiveSpectrum.top 𝒮)} (h : U = V)
    (s : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).1.obj (op U)) (x : V) :
    (h ▸ s).1 x = s.1 ⟨x.1, by simpa only [h] using x.2⟩ := by
  cases h
  rfl

/-- Transport of a homomorphism into sections along an equality of opens is transport of the values.
-/
private lemma castRingHom_apply {U V : Opens (ProjectiveSpectrum.top 𝒮)} (h : U = V)
    (φ : HomogeneousLocalization.Away 𝒮 1 →+*
      (ProjectiveSpectrum.Proj.structureSheaf 𝒮).1.obj (op U))
    (a : HomogeneousLocalization.Away 𝒮 1) :
    (h ▸ φ) a = h ▸ φ a := by
  cases h
  rfl

/-- The homomorphism from the degree-zero part of `S` to the global functions on `Proj(S)`; the
image of `a` has value `a / 1` at every point. -/
noncomputable def degreeZeroRingToGlobalSections :
    𝒮 0 →+* (ProjectiveSpectrum.Proj.structureSheaf 𝒮).1.obj (op ⊤) :=
  (show HomogeneousLocalization.Away 𝒮 1 →+*
      (ProjectiveSpectrum.Proj.structureSheaf 𝒮).1.obj (op ⊤) from
    (ProjectiveSpectrum.basicOpen_one 𝒮 ▸
      (ProjectiveSpectrum.Proj.awayToSection 𝒮 1).hom)).comp
    (HomogeneousLocalization.fromZeroRingHom 𝒮 (Submonoid.powers 1))

/-- The global function of `a` has value `a / 1` at every point. -/
private lemma degreeZeroRingToGlobalSections_apply (x : ProjectiveSpectrum.top 𝒮) (a : 𝒮 0) :
    (degreeZeroRingToGlobalSections 𝒮 a).1 ⟨x, trivial⟩ =
      HomogeneousLocalization.fromZeroRingHom 𝒮 x.asHomogeneousIdeal.toIdeal.primeCompl a := by
  unfold degreeZeroRingToGlobalSections
  dsimp
  rw [castRingHom_apply, castSection_apply (𝒮 := 𝒮) (ProjectiveSpectrum.basicOpen_one 𝒮)
    ((ProjectiveSpectrum.Proj.awayToSection 𝒮 1).hom
      (HomogeneousLocalization.fromZeroRingHom 𝒮 (Submonoid.powers 1) a)) ⟨x, trivial⟩]
  exact (fromZero_mapId (𝒮 := 𝒮) (Submonoid.powers_le.mpr (one_mem _)) a).symm

/-- The restriction to `D₊(f)` of the global function of `a` is `a / 1` in `S₍f₎`. -/
theorem degreeZeroRingToGlobalSections_basicOpen (f : S) (a : 𝒮 0) :
    (ProjectiveSpectrum.Proj.structureSheaf 𝒮).1.map
      (homOfLE le_top).op (degreeZeroRingToGlobalSections 𝒮 a) =
      (ProjectiveSpectrum.Proj.awayToSection 𝒮 f).hom
        (HomogeneousLocalization.fromZeroRingHom 𝒮 (Submonoid.powers f) a) := by
  ext x
  rw [Proj.res_apply, degreeZeroRingToGlobalSections_apply]
  apply congrArg HomogeneousLocalization.val
  exact (fromZero_mapId (𝒮 := 𝒮) (Submonoid.powers_le.mpr (show f ∈
      x.1.asHomogeneousIdeal.toIdeal.primeCompl from x.2)) a).symm

/-- The germ at `x` of the global function of `a` is `a / 1` in `S₍p₎`. -/
theorem degreeZeroRingToGlobalSections_stalk
    (x : ProjectiveSpectrum.top 𝒮) (a : 𝒮 0) :
    Proj.stalkIso' 𝒮 x
      ((ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.germ ⊤ x
        (show x ∈ (⊤ : Opens (ProjectiveSpectrum.top 𝒮)) from trivial)
        (degreeZeroRingToGlobalSections 𝒮 a)) =
      HomogeneousLocalization.fromZeroRingHom 𝒮
        x.asHomogeneousIdeal.toIdeal.primeCompl a := by
  rw [Proj.stalkIso'_germ, degreeZeroRingToGlobalSections_apply]

end Ring

section Module

variable {S : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]

/-- The degree-zero part of a graded module is a module over the degree-zero part of the ring. -/
noncomputable instance degreeZeroPieceModule : Module (𝒮 0) (𝒨 0) where
  smul a m := ⟨(a : S) • (m : M), by
    have h := SetLike.GradedSMul.smul_mem (A := 𝒮) (B := 𝒨) a.property m.property
    simpa only [show (0 : ℕ) +ᵥ (0 : ℤ) = 0 from rfl] using h⟩
  one_smul m := Subtype.ext (one_smul S (m : M))
  mul_smul a b m := Subtype.ext (mul_smul (a : S) (b : S) (m : M))
  smul_zero a := Subtype.ext (smul_zero (a : S))
  smul_add a m n := Subtype.ext (smul_add (a : S) (m : M) (n : M))
  add_smul a b m := Subtype.ext (add_smul (a : S) (b : S) (m : M))
  zero_smul m := Subtype.ext (zero_smul S (m : M))

omit [Decomposition 𝒨] [SetLike.GradedSMul 𝒮 𝒨] in
/-- The global function of an element `a` of degree zero acts on a fibre as the image of `a` in the
localization. -/
private theorem degreeZeroGlobalScalar_apply (a : 𝒮 0) (x : ProjectiveSpectrum.top 𝒮) :
    ProjectiveSpectrum.Proj.moduleScalarMap 𝒮 ⊤ (degreeZeroRingToGlobalSections 𝒮 a)
      ⟨x, trivial⟩ =
      algebraMap S (Localization x.asHomogeneousIdeal.toIdeal.primeCompl) a.1 := by
  change HomogeneousLocalization.val
    ((degreeZeroRingToGlobalSections 𝒮 a).1 ⟨x, trivial⟩) = _
  rw [← Proj.stalkIso'_germ 𝒮 ⊤ x trivial (degreeZeroRingToGlobalSections 𝒮 a),
    degreeZeroRingToGlobalSections_stalk]
  change Localization.mk a.1 (1 : x.asHomogeneousIdeal.toIdeal.primeCompl) = _
  exact Localization.mk_algebraMap (A := S) a.1

/-- The linear map from the degree-zero part of `M` to the global sections of `M̃`, `m ↦ m / 1`. -/
noncomputable def degreeZeroToGlobalSections :
    letI : Module (𝒮 0)
        ((ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op ⊤)) :=
      Module.compHom _ (degreeZeroRingToGlobalSections 𝒮)
    𝒨 0 →ₗ[𝒮 0] (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op ⊤) := by
  letI : Module (𝒮 0)
      ((ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op ⊤)) :=
    Module.compHom _ (degreeZeroRingToGlobalSections 𝒮)
  let toSections (m : 𝒨 0) : ProjectiveSpectrum.Proj.moduleSections 𝒮 𝒨 ⊤ :=
    ⟨fun x ↦ LocalizedModule.mk m.1 (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl),
      fun x ↦ ⟨⊤, x.2, 𝟙 _, 0, m.1, 1, m.2, SetLike.one_mem_graded 𝒮,
        fun y ↦ y.1.isPrime.one_notMem, fun _ ↦ rfl⟩⟩
  exact {
    toFun := toSections
    map_add' := fun m n ↦ Subtype.ext (funext fun x ↦ by
      change LocalizedModule.mk (m.1 + n.1) (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) =
        LocalizedModule.mk m.1 1 + LocalizedModule.mk n.1 1
      simp)
    map_smul' := fun a m ↦ Subtype.ext (funext fun x ↦ by
      change LocalizedModule.mk (a.1 • m.1) (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) =
        ProjectiveSpectrum.Proj.moduleScalarMap 𝒮 ⊤ (degreeZeroRingToGlobalSections 𝒮 a) x •
          LocalizedModule.mk m.1 1
      rw [degreeZeroGlobalScalar_apply 𝒮 a x.1, ← Localization.mk_algebraMap (A := S) a.1,
        LocalizedModule.mk_smul_mk]
      simp) }

omit [Decomposition 𝒨] in
/-- The global section of an element `m` of degree zero has value `m / 1` at every point. -/
theorem degreeZeroToGlobalSections_apply (m : 𝒨 0)
    (x : (⊤ : Opens (ProjectiveSpectrum.top 𝒮))) :
    (degreeZeroToGlobalSections 𝒮 𝒨 m).1 x =
      LocalizedModule.mk m.1 (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) := rfl

/-- The restriction to `D₊(f)` of the global section of an element `m` of degree zero is the
fraction `m / f ^ 0`. -/
theorem degreeZeroToGlobalSections_basicOpen {f : S} {d : ℕ}
    (hf : f ∈ 𝒮 d) (hd : 0 < d) (m : 𝒨 0) :
    ProjectiveSpectrum.Proj.associatedModuleSheafStandardOpenEquiv 𝒮 𝒨 hf hd
      ((ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.map (homOfLE le_top).op
        (degreeZeroToGlobalSections 𝒮 𝒨 m)) =
      ProjectiveSpectrum.Proj.degreeZeroFraction 𝒮 𝒨 hf 0 m.1
        (by simpa only [zero_smul] using m.2) := by
  let e := ProjectiveSpectrum.Proj.associatedModuleSheafStandardOpenEquiv 𝒮 𝒨 hf hd
  have hden (x : ProjectiveSpectrum.basicOpen 𝒮 f) :
      (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) =
        ⟨f ^ 0, x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem x.2 0⟩ :=
    Subtype.ext (pow_zero f).symm
  refine e.eq_symm_apply.mp (Subtype.ext (funext fun x ↦ ?_))
  change ((ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.map
      (homOfLE le_top).op (degreeZeroToGlobalSections 𝒮 𝒨 m)).1 x =
    (ProjectiveSpectrum.Proj.degreeZeroToSection 𝒮 𝒨 f
      (ProjectiveSpectrum.Proj.degreeZeroFraction 𝒮 𝒨 hf 0 m.1
        (by simpa only [zero_smul] using m.2))).1 x
  rw [ProjectiveSpectrum.Proj.degreeZeroToSection_fraction]
  change LocalizedModule.mk m.1 (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) = _
  rw [hden x]

omit [Decomposition 𝒨] in
/-- The germ at `x` of the global section of an element `m` of degree zero is `m / 1` in `M₍p₎`. -/
theorem degreeZeroToGlobalSections_stalk
    (x : ProjectiveSpectrum.top 𝒮) (m : 𝒨 0) :
    ((associatedModuleSheafStalkEquiv 𝒮 𝒨 x
      (associatedModuleSheafGerm 𝒮 𝒨 x ⊤
        (show x ∈ (⊤ : Opens (ProjectiveSpectrum.top 𝒮)) from trivial)
        (degreeZeroToGlobalSections 𝒮 𝒨 m)) : degreeZeroModuleAt 𝒮 𝒨 x) :
      ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) =
        LocalizedModule.mk m.1 (1 : x.asHomogeneousIdeal.toIdeal.primeCompl) :=
  associatedModuleSheafStalkEquiv_germ 𝒮 𝒨 x ⊤ trivial
    (degreeZeroToGlobalSections 𝒮 𝒨 m)

end Module

end DCAG.AlgebraicGeometry.ProjStalkGlobalSections
