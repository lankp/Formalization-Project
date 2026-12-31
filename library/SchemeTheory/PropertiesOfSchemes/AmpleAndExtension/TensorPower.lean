/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/AmpleAndExtension/TensorPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf

/-!
# Ampleness of tensor powers

## Main results

* `AlgebraicGeometry.isAmple_iff_tensorPower_isAmple`: an invertible module is ample if and only if
  its `n`-th tensor power is, for `n ≥ 1`.
* `AlgebraicGeometry.exists_section_power_nonvanishingOpen_eq`: a section of `L^⊗ n` has the
  nonvanishing locus of some section of `L^⊗ (n * m)`, for `m ≥ 1`.
* `AlgebraicGeometry.isAmple_iff_of_moduleIso`: ampleness is invariant under isomorphisms.
* `AlgebraicGeometry.tensorSections_nonvanishing_iff`: a tensor product of sections is nonzero at a
  point if and only if both sections are.

## Implementation notes

The local instances restate those of `DCAG.SheafOfModules` with the ring sheaf of the ringed space
of a scheme, which instance search does not unfold.

## References

* [Stacks Project, Tag 01PT](https://stacks.math.columbia.edu/tag/01PT)
* [EGA, II 4.5.6]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.SheafOfModules

universe v₁ u₁ w₁ u

namespace AlgebraicGeometry

/-- A module that is invertible in the sense of `DCAG.SheafOfModules.IsInvertible` is
so in the sense of `DCAG.SheafOfModules.IsInvertible`. The first is used for tensor powers, the
second for nonvanishing loci. -/
local instance stacksIsInvertible_of_isInvertible {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} (O : Cᵒᵖ ⥤ CommRingCat.{w₁})
    (hO : Presheaf.IsSheaf J (DCAG.ringPresheaf O))
    (L : _root_.SheafOfModules.{w₁} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO))
    [DCAG.SheafOfModules.IsInvertible O hO L] :
    DCAG.SheafOfModules.IsInvertible O hO L := by
  obtain ⟨F, hF, ⟨u⟩⟩ :=
    DCAG.SheafOfModules.IsInvertible.exists_tensorFunctor (O := O) (hO := hO) (L := L)
  exact ⟨F, hF, ⟨{ ι := u.ι, bijective := u.bijective }⟩⟩

/-- Presheaves of abelian groups on the opens of a scheme can be sheafified. -/
noncomputable local instance (X : Scheme.{u}) :
    HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

/-- On the opens of a scheme, a morphism of presheaves of abelian groups is inverted by
sheafification exactly when it is locally bijective. -/
noncomputable local instance (X : Scheme.{u}) :
    (Opens.grothendieckTopology ↥X).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

attribute [local instance 2000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

/-- The integer tensor powers of an invertible module over the structure sheaf of a scheme are
invertible. -/
noncomputable local instance isInvertible_tensorPowerOfSheaf (X : Scheme.{u})
    (M : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property))
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M] (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property
      (TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property M n) :=
  TensorPower.isInvertible_tensorPower X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property M n

/-- The integer tensor powers of an invertible module on a scheme are invertible. -/
noncomputable local instance isInvertible_tensorPowerOfScheme (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L] (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property
      (TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L n) :=
  TensorPower.isInvertible_tensorPower X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L n

/-- The stalk of a module over the structure sheaf of a scheme is a module over the local ring. -/
noncomputable local instance stalkModuleOfSheaf {X : Scheme.{u}}
    (M : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property)) (x : X) :
    Module (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x)
      (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace M.val x) :=
  DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace M.val x

/-- The stalk of a module on a scheme is a module over the local ring. -/
noncomputable local instance stalkModuleOfSchemeModules {X : Scheme.{u}} (F : X.Modules) (x : X) :
    Module (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x)
      (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace F.val x) :=
  DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace F.val x

open Opposite TensorProduct

/-- The map from the tensor product of sections to the sections of the tensor product commutes with
restriction. -/
theorem toTensorSheafSection_map {X : Scheme.{u}} (F G : X.Modules)
    {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) (m : F.val.obj U) (n : G.val.obj U) :
    (Invertible.tensorProduct X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property F G).val.map f
      (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace F G U
        (m ⊗ₜ[X.presheaf.obj U] n)) =
    DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace F G V
      (F.val.map f m ⊗ₜ[X.presheaf.obj V] G.val.map f n) :=
  (PresheafOfModules.naturality_apply
    ((Tensor.sheafificationAdjunction
      (⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩ : Sheaf _ CommRingCat.{u})).unit.app
        (PresheafOfModules.tensorObj (O := X.toRingedSpace.presheaf) F.val G.val)) f
    (m ⊗ₜ[X.presheaf.obj U] n)).symm

/-- The tensor product of two global sections. -/
noncomputable def tensorSections {X : Scheme.{u}} (F G : X.Modules)
    (s : F.sections) (t : G.sections) :
    (Invertible.tensorProduct X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property F G).sections := by
  classical
  refine PresheafOfModules.sectionsMk (fun U ↦
    DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace F G U
      ((s.eval U) ⊗ₜ[X.presheaf.obj U] (t.eval U))) ?_
  intro U V f
  rw [toTensorSheafSection_map, PresheafOfModules.sections_property,
    PresheafOfModules.sections_property]

/-- The `(n + 1)`-st tensor power of a global section. -/
private noncomputable def tensorPowerSection {X : Scheme.{u}} {L : X.Modules}
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (s : L.sections) : (n : ℕ) →
      (TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L ((n + 1 : ℕ) : ℤ)).sections
  | 0 => SheafOfModules.sectionsMap
      (TensorPower.tensorPowerOneIso X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L).symm.hom s
  | n + 1 => SheafOfModules.sectionsMap
      (TensorPower.tensorPowerSuccIso X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L ((n + 1 : ℕ) : ℤ)).hom
      (tensorSections
        (TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L ((n + 1 : ℕ) : ℤ)) L
        (tensorPowerSection s n) s)

/-- The germ of a tensor product of sections is the tensor product of the germs. -/
private theorem tensorSections_stalk {X : Scheme.{u}} {F G : X.Modules}
    (s : F.sections) (t : G.sections) (x : X) :
    let T := Invertible.tensorProduct X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property F G
    (DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso X.toRingedSpace x F G)
        (DCAG.SheafOfModules.TensorStalkRingedSpace.grpGerm X.toRingedSpace T.val x ⊤ (by simp)
          ((tensorSections F G s t).eval (op ⊤))) =
      (DCAG.SheafOfModules.TensorStalkRingedSpace.grpGerm X.toRingedSpace F.val x ⊤ (by simp)
        (s.eval (op ⊤))) ⊗ₜ[
        DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x]
      (DCAG.SheafOfModules.TensorStalkRingedSpace.grpGerm X.toRingedSpace G.val x ⊤ (by simp)
        (t.eval (op ⊤))) :=
  DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso_germ X.toRingedSpace x F G ⊤ (by simp)
    (s.eval (op ⊤)) (t.eval (op ⊤))

/-- An element of a module over a local ring that is not in `𝔪 • M` has nonzero image under some
linear map to the residue field. -/
private theorem exists_residueLinearMap {R : Type*} [CommRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (m : M)
    (hm : m ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) :
    ∃ f : M →ₗ[R] IsLocalRing.ResidueField R, f m ≠ 0 := by
  let I := IsLocalRing.maximalIdeal R
  let Q := M ⧸ (I • (⊤ : Submodule R M))
  let k := IsLocalRing.ResidueField R
  let : Module k Q := Module.instQuotientIdealSubmoduleHSMulTop M I
  let : IsScalarTower R k Q :=
    inferInstanceAs (IsScalarTower R (R ⧸ I) Q)
  let v : Q := (I • (⊤ : Submodule R M)).mkQ m
  have hv : v ≠ 0 := fun h ↦ hm ((Submodule.Quotient.mk_eq_zero _).mp h)
  let b := Module.Free.chooseBasis k Q
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hv)
  let g : Q →ₗ[k] k := b.coord i
  let f : M →ₗ[R] k := (g.restrictScalars R).comp
    (I • (⊤ : Submodule R M)).mkQ
  refine ⟨f, ?_⟩
  change b.coord i v ≠ 0
  simpa [Module.Basis.coord] using hi

/-- Multiplication of the residue field, as a linear map from the tensor product. -/
private noncomputable def residueTensorMulMap {R : Type*} [CommRing R] [IsLocalRing R] :
    IsLocalRing.ResidueField R ⊗[R] IsLocalRing.ResidueField R →ₗ[R]
      IsLocalRing.ResidueField R :=
  TensorProduct.lift (LinearMap.mul R (IsLocalRing.ResidueField R))

/-- Over a local ring, `m ⊗ n` is not in `𝔪 • (M ⊗ N)` if and only if `m` is not in `𝔪 • M` and `n`
is not in `𝔪 • N`. -/
private theorem tensor_not_mem_maximalIdeal_iff {R : Type*} [CommRing R] [IsLocalRing R]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (m : M) (n : N) :
    m ⊗ₜ[R] n ∉ IsLocalRing.maximalIdeal R •
        (⊤ : Submodule R (M ⊗[R] N)) ↔
      m ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ∧
        n ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) := by
  constructor
  · exact fun h ↦ ⟨fun hm ↦ h (Submodule.smul_top_le_comap_smul_top _ ((mk R M N).flip n) hm),
      fun hn ↦ h (Submodule.smul_top_le_comap_smul_top _ (mk R M N m) hn)⟩
  · rintro ⟨hm, hn⟩ hmem
    let k := IsLocalRing.ResidueField R
    obtain ⟨f, hf⟩ := exists_residueLinearMap m hm
    obtain ⟨g, hg⟩ := exists_residueLinearMap n hn
    let ψ : M ⊗[R] N →ₗ[R] k :=
      (residueTensorMulMap (R := R)).comp (TensorProduct.map f g)
    have hz (z : M ⊗[R] N) (hz : z ∈ IsLocalRing.maximalIdeal R •
        (⊤ : Submodule R (M ⊗[R] N))) : ψ z = 0 := by
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro r hr z hz
        have hr0 : algebraMap R k r = 0 := (IsLocalRing.residue_eq_zero_iff r).mpr hr
        rw [map_smul, Algebra.smul_def, hr0, zero_mul]
      · intro a b ha hb
        simp [map_add, ha, hb]
    have hval : ψ (m ⊗ₜ[R] n) = f m * g n := by
      change residueTensorMulMap ((TensorProduct.map f g) (m ⊗ₜ[R] n)) = _
      rw [TensorProduct.map_tmul, residueTensorMulMap, TensorProduct.lift.tmul,
        LinearMap.mul_apply']
    exact mul_ne_zero hf hg (hval.symm.trans (hz _ hmem))

/-- A linear equivalence `M ≃ N` maps `𝔪 • M` onto `𝔪 • N`. -/
private theorem linearEquiv_mem_maximalIdeal_smul_iff
    {R : Type*} [CommRing R] [IsLocalRing R]
    {M N : Type*} [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (m : M) :
    e m ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) ↔
      m ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) :=
  ⟨fun hm ↦ by simpa using Submodule.smul_top_le_comap_smul_top _ (e.symm : N →ₗ[R] M) hm,
    fun hm ↦ Submodule.smul_top_le_comap_smul_top _ (e : M →ₗ[R] N) hm⟩

/-- A tensor product of global sections is nonzero at a point if and only if both sections are. -/
theorem tensorSections_nonvanishing_iff {X : Scheme.{u}}
    {F G : X.Modules} (s : F.sections) (t : G.sections) (x : X) :
    x ∈ nonvanishingLocus (X := X.toRingedSpace)
        (Invertible.tensorProduct X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property F G)
        (tensorSections F G s t) ↔
      x ∈ nonvanishingLocus (X := X.toRingedSpace) F s ∧
      x ∈ nonvanishingLocus (X := X.toRingedSpace) G t := by
  let R := DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x
  let T := Invertible.tensorProduct X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property F G
  let e := DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso X.toRingedSpace x F G
  have hst := @linearEquiv_mem_maximalIdeal_smul_iff R _ _ _ _ _
    (DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace T.val x) _ _ e
    (DCAG.SheafOfModules.TensorStalkRingedSpace.grpGerm X.toRingedSpace T.val x ⊤ (by simp)
      ((tensorSections F G s t).eval (op ⊤)))
  let W := DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace F.val x ⊗[R]
    DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace G.val x
  have hval := congrArg (fun z : W ↦
    z ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R W)) (tensorSections_stalk s t x)
  exact (not_congr ((Iff.of_eq hval).symm.trans hst)).symm.trans (tensor_not_mem_maximalIdeal_iff
    (DCAG.SheafOfModules.TensorStalkRingedSpace.grpGerm X.toRingedSpace F.val x ⊤ (by simp)
      (s.eval (op ⊤)))
    (DCAG.SheafOfModules.TensorStalkRingedSpace.grpGerm X.toRingedSpace G.val x ⊤ (by simp)
      (t.eval (op ⊤))))

/-- The isomorphism of tensor powers induced by an isomorphism of invertible modules. -/
private noncomputable def tensorPowerIso {X : Scheme.{u}} {L M : X.Modules}
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M]
    (e : L ≅ M) : (n : ℕ) →
      TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (n : ℤ) ≅
      TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property M (n : ℤ)
  | 0 => Iso.refl _
  | n + 1 =>
      (TensorPower.tensorPowerSuccIso X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (n : ℤ)).symm ≪≫
      Invertible.tensorProductIso X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property
        (tensorPowerIso e n) e ≪≫
      TensorPower.tensorPowerSuccIso X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property M (n : ℤ)

/-- A global section and its image under an isomorphism of invertible modules have the same open
nonvanishing locus. -/
private theorem nonvanishingOpen_sectionsMap_iso {X : Scheme.{u}} {L M : X.Modules}
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M]
    (e : L ≅ M) (s : L.sections) :
    nonvanishingOpen (X := X.toRingedSpace) M (SheafOfModules.sectionsMap e.hom s) =
      nonvanishingOpen (X := X.toRingedSpace) L s := by
  ext y
  exact Set.ext_iff.mp (nonvanishingLocus_sectionsMap X.toRingedSpace e s) y

/-- Let `L` be ample. If every section of a positive power of `L` has the nonvanishing locus of a
section of a positive power of `M`, then `M` is ample. -/
private theorem isAmple_of_exists_section_nonvanishingOpen_eq {X : Scheme.{u}} (L M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M]
    (hL : Scheme.Modules.IsAmple X L)
    (h : ∀ k : ℕ, 1 ≤ k → ∀ s : (TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (k : ℤ)).sections,
      ∃ k' : ℕ, 1 ≤ k' ∧ ∃ t : (TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property M (k' : ℤ)).sections,
        nonvanishingOpen (X := X.toRingedSpace) _ t =
          nonvanishingOpen (X := X.toRingedSpace) _ s) :
    Scheme.Modules.IsAmple X M := by
  obtain ⟨hc, hx⟩ := (Scheme.Modules.isAmple_iff X L).1 hL
  refine (Scheme.Modules.isAmple_iff X M).2 ⟨hc, fun x ↦ ?_⟩
  obtain ⟨k, hk, s, hs, haff⟩ := hx x
  obtain ⟨k', hk', t, ht⟩ := h k hk s
  exact ⟨k', hk', t, ht ▸ hs, ht ▸ haff⟩

/-- An invertible module isomorphic to an ample one is ample. -/
theorem isAmple_of_moduleIso {X : Scheme.{u}} {L M : X.Modules}
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M]
    (e : L ≅ M) (hL : Scheme.Modules.IsAmple X L) : Scheme.Modules.IsAmple X M :=
  isAmple_of_exists_section_nonvanishingOpen_eq L M hL fun n hn s ↦
    ⟨n, hn, SheafOfModules.sectionsMap (tensorPowerIso e n).hom s,
      nonvanishingOpen_sectionsMap_iso _ s⟩

/-- Of two isomorphic invertible modules, one is ample if and only if the other is. -/
theorem isAmple_iff_of_moduleIso {X : Scheme.{u}} {L M : X.Modules}
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M]
    (e : L ≅ M) : Scheme.Modules.IsAmple X L ↔ Scheme.Modules.IsAmple X M :=
  ⟨isAmple_of_moduleIso e, isAmple_of_moduleIso e.symm⟩

/-- The isomorphism `L^⊗ a ⊗ L^⊗ b ≅ L^⊗ (a + b)` for natural numbers `a` and `b`. -/
private noncomputable def powerAddIso (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (a : ℕ) : (b : ℕ) →
      Invertible.tensorProduct X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property
        (TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (a : ℤ))
        (TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (b : ℤ)) ≅
      TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L ((a + b : ℕ) : ℤ)
  | 0 =>
      Invertible.tensorProductIso X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property (Iso.refl _)
          (TensorPower.tensorPowerReindex X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L
            (by simp : (((0 : ℕ) : ℤ)) = 0)) ≪≫
        Invertible.tensorProductRightUnitor X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property _ ≪≫
        TensorPower.tensorPowerReindex X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (by simp)
  | b + 1 =>
      Invertible.tensorProductIso X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property (Iso.refl _)
          (TensorPower.tensorPowerSuccIso X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (b : ℤ)).symm ≪≫
        (Invertible.tensorProductAssociator X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property _ _ _).symm ≪≫
        Invertible.tensorProductIso X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property (powerAddIso X L a b)
          (Iso.refl _) ≪≫
        TensorPower.tensorPowerSuccIso X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L ((a + b : ℕ) : ℤ) ≪≫
        TensorPower.tensorPowerReindex X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (by push_cast; ring)

/-- The isomorphism `(L^⊗ n)^⊗ k ≅ L^⊗ (n * k)` for natural numbers `n` and `k`. -/
private noncomputable def powerMulIso (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (n : ℕ) : (k : ℕ) →
      TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property
        (TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (n : ℤ)) (k : ℤ) ≅
      TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L ((n * k : ℕ) : ℤ)
  | 0 => Iso.refl _
  | k + 1 =>
      (TensorPower.tensorPowerSuccIso X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property
          (TensorPower.tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property L (n : ℤ)) (k : ℤ)).symm ≪≫
        Invertible.tensorProductIso X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property
          (powerMulIso X L n k) (Iso.refl _) ≪≫
        powerAddIso X L (n * k) n ≪≫
        TensorPower.tensorPowerReindex X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (by
            rw [Nat.mul_succ, Int.natCast_add])

/-- If a positive tensor power of `L` is ample, then `L` is ample. -/
private theorem isAmple_of_tensorPower_isAmple {X : Scheme.{u}} (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (n : ℕ) (hn : 1 ≤ n)
    (h : Scheme.Modules.IsAmple X
      (TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (n : ℤ))) :
    Scheme.Modules.IsAmple X L :=
  isAmple_of_exists_section_nonvanishingOpen_eq _ L h fun k hk s ↦
    ⟨n * k, Nat.mul_pos hn hk, SheafOfModules.sectionsMap (powerMulIso X L n k).hom s,
      nonvanishingOpen_sectionsMap_iso _ s⟩

/-- A tensor power of a section is nonzero at a point if and only if the section is. -/
private theorem tensorPowerSection_nonvanishingLocus {X : Scheme.{u}} {L : X.Modules}
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (s : L.sections) (n : ℕ) (x : X) :
    x ∈ nonvanishingLocus (X := X.toRingedSpace)
        (TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L ((n + 1 : ℕ) : ℤ))
        (tensorPowerSection s n) ↔
      x ∈ nonvanishingLocus (X := X.toRingedSpace) L s := by
  induction n with
  | zero =>
      exact Set.ext_iff.mp (nonvanishingLocus_sectionsMap X.toRingedSpace
        (TensorPower.tensorPowerOneIso X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L).symm s) x
  | succ n ih =>
      let Ln := TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L ((n + 1 : ℕ) : ℤ)
      let e := TensorPower.tensorPowerSuccIso X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L ((n + 1 : ℕ) : ℤ)
      exact (Set.ext_iff.mp (nonvanishingLocus_sectionsMap X.toRingedSpace e
        (tensorSections Ln L (tensorPowerSection s n) s)) x).trans <|
        (tensorSections_nonvanishing_iff (tensorPowerSection s n) s x).trans
          (and_iff_right_of_imp ih.mpr)

/-- A tensor power of a section has the nonvanishing locus of the section. -/
private theorem nonvanishingOpen_tensorPowerSection {X : Scheme.{u}} {L : X.Modules}
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (s : L.sections) (n : ℕ) :
    nonvanishingOpen (X := X.toRingedSpace) _ (tensorPowerSection s n) =
      nonvanishingOpen (X := X.toRingedSpace) L s := by
  ext x
  exact tensorPowerSection_nonvanishingLocus s n x

/-- For every section `s` of `L^⊗ n` and `m ≥ 1` there is a section of `L^⊗ (n * m)` with the
nonvanishing locus of `s`. -/
theorem exists_section_power_nonvanishingOpen_eq {X : Scheme.{u}} (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (n : ℕ) (s : (TensorPower.tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ t : (TensorPower.tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L ((n * m : ℕ) : ℤ)).sections,
      nonvanishingOpen (X := X.toRingedSpace) _ t =
        nonvanishingOpen (X := X.toRingedSpace) _ s := by
  cases m with
  | zero => lia
  | succ m =>
      exact ⟨_, (nonvanishingOpen_sectionsMap_iso (powerMulIso X L n (m + 1)) _).trans
        (nonvanishingOpen_tensorPowerSection s m)⟩

/-- For `n ≥ 1`, an invertible module is ample if and only if its `n`-th tensor power is. -/
@[stacks 01PT, ega "II 4.5.6" "(i)"]
theorem isAmple_iff_tensorPower_isAmple (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (n : ℕ) (hn : 1 ≤ n) :
    Scheme.Modules.IsAmple X L ↔
    Scheme.Modules.IsAmple X
        (TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (n : ℤ)) := by
  refine ⟨fun hL ↦ isAmple_of_exists_section_nonvanishingOpen_eq L _ hL fun k hk s ↦ ?_,
    isAmple_of_tensorPower_isAmple L n hn⟩
  have hsub : (((n - 1 + 1 : ℕ) : ℤ)) = (n : ℤ) := by lia
  have hcomm : ((k * n : ℕ) : ℤ) = ((n * k : ℕ) : ℤ) := by rw [Nat.mul_comm]
  let e := TensorPower.tensorPowerReindex X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property
      (TensorPower.tensorPower X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L (k : ℤ)) hsub ≪≫
    powerMulIso X L k n ≪≫
    TensorPower.tensorPowerReindex X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L hcomm ≪≫
    (powerMulIso X L n k).symm
  exact ⟨k, hk, SheafOfModules.sectionsMap e.hom (tensorPowerSection s (n - 1)),
    (nonvanishingOpen_sectionsMap_iso e _).trans (nonvanishingOpen_tensorPowerSection s _)⟩

end AlgebraicGeometry
