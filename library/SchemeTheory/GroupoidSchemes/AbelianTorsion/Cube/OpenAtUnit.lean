/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianTorsion/Cube/OpenAtUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.OpenSubgroup
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.FibreSubgroup
public import SchemeTheory.Descent.TrivialOverBaseCover
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.AssemblyStructureSheaf
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.OpenAtUnit.CubeSetup
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.OpenAtUnit.FormalLift
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.OpenAtUnit.Induction
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.OpenAtUnit.LevelZero
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.OpenAtUnit.Transport
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.Thickening.FaceSections
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.Thickening.FlatSections
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.Thickening.OpenTransport
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.Thickening.PointBaseChange
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.Faces

/-!
# Openness at the unit for the theorem of the cube

Let `A` be an abelian variety over an algebraically closed field `k`, and let `N` be an invertible
module on `A × A × A` which is trivial on the three faces `e × A × A`, `A × e × A` and
`A × A × e`. Then there is an open neighborhood `U` of the unit `e` of the third factor such
that `N` is trivial over `A × A × U`.

## Main results

* `DCAG.Groupoids.exists_opens_isTrivial_of_isTrivial_cubeFace`: the statement above.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Opposite
open RingedSpaceModuleAdjunction DCAG.CubeOpenAtUnit
open DCAG.Cohomology.FormalFunctions (baseIdealSheaf)
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Groupoids

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [AlgebraicGeometry.IsAbelianVariety k A]

omit [IsAlgClosed k] in
/-- The closed point of `Spec k` maps, along `Spec k ⟶ Spec R`, into `V(ker(R ⟶ k))`. -/
theorem mem_range_truncationBase_ker {R : Type u} [CommRing R]
    (φ₀ : CommRingCat.of R ⟶ CommRingCat.of k) :
    (Spec.map φ₀).base (IsLocalRing.closedPoint k) ∈
      Set.range (DCAG.FormalNeighbourhood.truncationBase (RingHom.ker φ₀.hom) 0).base := by
  have : (RingHom.ker φ₀.hom).IsPrime := RingHom.ker_isPrime _
  refine ⟨⟨(Ideal.comap φ₀.hom ⊥).map (Ideal.Quotient.mk _), ?_⟩, ?_⟩
  · rw [← RingHom.ker_eq_comap_bot]
    refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker, pow_one]
  · apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk _) (Ideal.map (Ideal.Quotient.mk _) _) =
      Ideal.comap φ₀.hom (IsLocalRing.maximalIdeal k)
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
    refine sup_eq_left.2 fun a ha ↦ ?_
    rwa [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, pow_one] at ha

omit [IsAlgClosed k] in
/-- The unit of `A` factors through an affine chart `Spec R` of `A`, and `R` is Noetherian. -/
private theorem exists_affineChart_unitPt :
    ∃ (R : Type u) (_ : CommRing R) (σ : Spec (.of R) ⟶ A.left) (φ₀ : R →+* k),
      IsOpenImmersion σ ∧ IsNoetherianRing R ∧ Function.Surjective φ₀ ∧
        Spec.map (CommRingCat.ofHom φ₀) ≫ σ = unitPt A := by
  obtain ⟨U, hU, heU, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := unitPt A (IsLocalRing.closedPoint k)) (U := ⊤) trivial
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have hrange : Set.range (unitPt A) ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨y, rfl⟩
    have hy : y = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    rwa [hU.range_fromSpec, hy]
  obtain ⟨φ₀, hφ₀⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec (unitPt A) hrange)
  have he : Spec.map φ₀ ≫ hU.fromSpec = unitPt A := by rw [hφ₀, IsOpenImmersion.lift_fac]
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (hU.fromSpec ≫ A.hom)
  have hψφ : ψ ≫ φ₀ = 𝟙 _ := Spec.map_injective <| by
    rw [Spec.map_comp, hψ, ← Category.assoc, he, unitPt_hom, Spec.map_id]
  exact ⟨Γ(A.left, U), inferInstance, hU.fromSpec, φ₀.hom, inferInstance,
    IsLocallyNoetherian.component_noetherian ⟨U, hU⟩,
    fun y ↦ ⟨ψ.hom y, RingHom.congr_fun (congrArg CommRingCat.Hom.hom hψφ) y⟩, he⟩

/-- The classes in `H¹(A × A, 𝒪)` are detected on `e × A` and `A × e`. -/
private theorem eq_zero_of_forall_H1_faceToW_eq_zero
    (c : (H (A ⊗ A).left 1).obj (SheafOfModules.unit (A ⊗ A).left.ringCatSheaf))
    (hc : ∀ i, ((H (A ⊗ A).left 1).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (faceToW A i).left).unit.app
        (SheafOfModules.unit (A ⊗ A).left.ringCatSheaf))).hom c = 0) : c = 0 := by
  have := isIso_appTop_hom A
  refine DCAG.KunnethLowDegree.injective_H1_faces k A.hom A.hom (unitPt A) (unitPt_hom A)
    (unitPt A) (unitPt_hom A) (a₂ := 0) ?_
  have h0 := hc 0
  have h1 := hc 1
  simp only [faceToW, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (h1.trans (LinearMap.map_zero _).symm) (h0.trans (LinearMap.map_zero _).symm)

section Chart

variable {R : Type u} [CommRing R] (σ : Spec (.of R) ⟶ A.left) (N : (cubeObj A).left.Modules)

/-- The restriction of a module `N` on `A × A × A` to `(A × A × A) ×_A Spec R`. -/
private abbrev cubePullback : (cubeT A σ).Modules := (Scheme.Modules.pullback (cubeFst A σ)).obj N

omit [IsAlgClosed k] in
/-- On a face where `N` is trivial, global sections lift through the thickenings. -/
private theorem surjective_quoDrop_cubeFace
    (h₁ : DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (pullbackOver (cubeFace₁ A) N))
    (h₂ : DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (pullbackOver (cubeFace₂ A) N)) (m : Ideal R) (n : ℕ) (i : Fin 2) :
    Function.Surjective ((quoDrop (cubeFace A σ i ≫ cubeBase A σ) m
      ((Scheme.Modules.pullback (cubeFace A σ i)).obj (cubePullback A σ N)) (n + 1)).app ⊤) := by
  have := isIso_appTop_hom A
  obtain ⟨e⟩ := nonempty_pullback_pullback_iso_unit (cubeFst A σ) N (cubeFace A σ i)
    (pullback.fst _ _) (faceOf A i).left (cubeFace_fst A σ i) (by fin_cases i; exacts [h₁, h₂])
  refine surjective_quoDrop_app_top_of_iso_unit A.hom (σ ≫ A.hom)
    (pullback.fst _ _ ≫ pullback.fst A.hom A.hom) _ ?_ m _ e n
  rw [cubeFace_base]
  exact isPullback_faceT A σ

variable {φ₀ : R →+* k} (hφ₀ : Function.Surjective φ₀)
  (he : Spec.map (CommRingCat.ofHom φ₀) ≫ σ = unitPt A)
  (h₃ : DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
    (pullbackOver (cubeFace₃ A) N))

omit [IsAlgClosed k] [AlgebraicGeometry.IsAbelianVariety k A] in
include h₃ in
/-- If `N` is trivial on `A × A × e`, its restriction along the section `w ↦ (w, e)` is trivial. -/
private theorem nonempty_pullback_cubeSection_iso_unit :
    Nonempty ((Scheme.Modules.pullback (cubeSection A σ he)).obj (cubePullback A σ N) ≅
      SheafOfModules.unit (A ⊗ A).left.ringCatSheaf) :=
  nonempty_pullback_pullback_iso_unit (cubeFst A σ) N (cubeSection A σ he) (𝟙 _)
    (cubeFace₃ A).left ((cubeSection_fst A σ he).trans (Category.id_comp _).symm) h₃

include hφ₀ he h₃ in
/-- The classes in `H¹` of `N` at level one are detected on the two faces. -/
private theorem eq_zero_of_forall_H1_cubeFace_eq_zero [(cubePullback A σ N).IsQuasicoherent]
    (c : (H (cubeT A σ) 1).obj (quo (cubeBase A σ) (RingHom.ker φ₀) (cubePullback A σ N) 1))
    (hc : ∀ i, ((H (cubeT A σ) 1).map
      ((Face.ofClosedImmersion (cubePullback A σ N) (cubeFace A σ i)).quoMap
        (g := cubeBase A σ) (I := RingHom.ker φ₀) 1)).hom c = 0) : c = 0 := by
  obtain ⟨_, hs⟩ := ker_eq_baseIdealSheaf_of_isPullback φ₀ hφ₀ (cubeBase A σ) _ _
    (isPullback_cubeSection A σ he)
  obtain ⟨_, hs'⟩ := ker_eq_baseIdealSheaf_of_isPullback φ₀ hφ₀ (faceBase A σ) _ _
    (isPullback_faceSection A σ he)
  obtain ⟨τ⟩ := nonempty_pullback_cubeSection_iso_unit A σ N he h₃
  exact jointlyInjective_quoMap_one (cubeBase A σ) (RingHom.ker φ₀) (cubePullback A σ N)
    (cubeSection A σ he) hs (fun i ↦ cubeFace A σ i) (fun _ ↦ faceSection A σ he)
    (fun i ↦ by rw [cubeFace_base]; exact hs') (fun i ↦ (faceToW A i).left)
    (fun i ↦ faceToW_cubeSection A σ he i) τ (eq_zero_of_forall_H1_faceToW_eq_zero A) c hc

include hφ₀ he h₃ in
/-- If `N` is invertible and trivial on the three faces, every section of `N` at level one lifts to
every thickening. -/
private theorem exists_quoDropOne_eq [IsNoetherianRing R]
    [hN : DCAG.SheafOfModules.IsInvertible (cubeT A σ).sheaf.obj
      (cubeT A σ).ringCatSheaf.property (cubePullback A σ N)]
    [(cubePullback A σ N).IsQuasicoherent]
    (h₁ : DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (pullbackOver (cubeFace₁ A) N))
    (h₂ : DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (pullbackOver (cubeFace₂ A) N))
    (t₀ : Γ(quo (cubeBase A σ) (RingHom.ker φ₀) (cubePullback A σ N) 1, ⊤)) (n : ℕ) :
    ∃ t : Γ(quo (cubeBase A σ) (RingHom.ker φ₀) (cubePullback A σ N) (n + 1), ⊤),
      (quoDropOne (cubeBase A σ) (RingHom.ker φ₀) (cubePullback A σ N) n).app ⊤ t = t₀ := by
  have : (RingHom.ker φ₀).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hφ₀
  have (i : Fin 2) : Flat (cubeFace A σ i ≫ cubeBase A σ) := by
    rw [cubeFace_base]
    infer_instance
  have : DCAG.SheafOfModules.IsInvertible (cubeT A σ).presheaf (cubeT A σ).ringCatSheaf.property
    (cubePullback A σ N) := hN
  refine exists_lift_of_faces (cubeBase A σ) (RingHom.ker φ₀) (cubePullback A σ N)
    (fun U ↦ ⟨flat_baseSectionHom _ U, flat_sections_of_isInvertible _ U⟩)
    (fun i ↦ Face.ofClosedImmersion (cubePullback A σ N) (cubeFace A σ i)) (fun i U ↦ ?_)
    (surjective_quoDrop_cubeFace A σ N h₁ h₂ (RingHom.ker φ₀))
    (eq_zero_of_forall_H1_cubeFace_eq_zero A σ N hφ₀ he h₃) t₀ n
  exact ⟨flat_baseSectionHom (cubeFace A σ i ≫ cubeBase A σ) U, flat_sections_of_isInvertible
    ((Scheme.Modules.pullback (cubeFace A σ i)).obj (cubePullback A σ N)) U⟩

end Chart

/-- Let `s : W ⟶ X` be a closed immersion cut out by `I · 𝒪_X`. If `s^* ℒ` is trivial, some section
of `ℒ / Iℒ` generates `s^* ℒ` everywhere. -/
private theorem exists_forall_mem_nonvanishingLocus {R : Type u} [CommRing R] {X W : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) (I : Ideal R) (L : X.Modules) (s : W ⟶ X) [IsClosedImmersion s]
    [L.IsQuasicoherent] (hs : s.ker = baseIdealSheaf R I g ^ 1)
    (τ : (Scheme.Modules.pullback s).obj L ≅ SheafOfModules.unit W.ringCatSheaf) :
    ∃ t₀ : Γ(quo g I L 1, ⊤), ∀ y,
      y ∈ DCAG.Ample.nonvanishingLocus ((Scheme.Modules.pullback s).obj L)
        ((DCAG.Algebraization.idealQuotientPushforwardIso
          (baseIdealSheaf R I g) 1 L s hs).hom.app ⊤ t₀) := by
  let α := DCAG.Algebraization.idealQuotientPushforwardIso (baseIdealSheaf R I g) 1 L s hs
  let t : Γ((Scheme.Modules.pullback s).obj L, ⊤) := τ.inv.app ⊤ (1 : Γ(W, ⊤))
  refine ⟨α.inv.app ⊤ t, fun y ↦ ?_⟩
  have h₁ : α.hom.app ⊤ (α.inv.app ⊤ t) = t := congrArg (fun φ ↦ φ.app ⊤ t) α.inv_hom_id
  have h₂ : DCAG.Ample.nonvanishingLocus ((Scheme.Modules.pullback s).obj L) t = Set.univ :=
    (DCAG.Ample.nonvanishingLocus_congr τ.symm
      (show Γ(SheafOfModules.unit W.ringCatSheaf, ⊤) from (1 : Γ(W, ⊤)))).trans
        (DCAG.Models.nonvanishingLocus_unit_one _)
  rw [h₁, h₂]
  trivial

/-- Openness at the unit. An invertible module on `A × A × A` trivial on the three faces is
trivial over `A × A × U` for an open neighborhood `U` of the unit of the third factor. -/
theorem exists_opens_isTrivial_of_isTrivial_cubeFace
    (N : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace))
    (hN : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N)
    (h₁ : DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (pullbackOver (cubeFace₁ A) N))
    (h₂ : DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (pullbackOver (cubeFace₂ A) N))
    (h₃ : DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (pullbackOver (cubeFace₃ A) N)) :
    ∃ U : A.left.Opens, η[A].left (IsLocalRing.closedPoint k) ∈ U ∧
      DCAG.SheafOfModules.IsTrivial (pullback (cubeProj₃ A).left U.ι).presheaf
        (pullback (cubeProj₃ A).left U.ι).ringCatIsSheaf
        ((modulePullback (pullback.fst (cubeProj₃ A).left U.ι).toLRSHom.toShHom).obj N) := by
  obtain ⟨R, _, σ, φ₀, _, _, hφ₀, he⟩ := exists_affineChart_unitPt A
  have := hN
  have hNP : DCAG.SheafOfModules.IsInvertible (cubeT A σ).presheaf
      (cubeT A σ).ringCatSheaf.property (cubePullback A σ N) :=
    DCAG.ProjectiveBundleQuotients.isInvertible_pullback_obj (cubeFst A σ) N
  have : DCAG.SheafOfModules.IsInvertible (cubeT A σ).sheaf.obj
      (cubeT A σ).ringCatSheaf.property (cubePullback A σ N) := hNP
  have : (cubePullback A σ N).IsQuasicoherent :=
    DCAG.Divisors.isQuasicoherent_of_isInvertible _
  obtain ⟨_, hs⟩ := ker_eq_baseIdealSheaf_of_isPullback φ₀ hφ₀ (cubeBase A σ) _ _
    (isPullback_cubeSection A σ he)
  obtain ⟨τ⟩ := nonempty_pullback_cubeSection_iso_unit A σ N he h₃
  obtain ⟨t₀, ht₀⟩ := exists_forall_mem_nonvanishingLocus (cubeBase A σ) (RingHom.ker φ₀)
    (cubePullback A σ N) (cubeSection A σ he) hs τ
  obtain ⟨U, hU, htriv⟩ := exists_isTrivial_of_lifts (cubeBase A σ) (RingHom.ker φ₀)
    (cubePullback A σ N) (cubeSection A σ he) hs t₀ ht₀
    (exists_quoDropOne_eq A σ N hφ₀ he h₃ h₁ h₂ t₀) _
    (mem_range_truncationBase_ker (CommRingCat.ofHom φ₀))
  exact ⟨σ ''ᵁ U, ⟨_, hU, congrArg (fun f ↦ f (IsLocalRing.closedPoint k)) he⟩,
    isTrivial_pullback_fst_image (cubeProj₃ A).left σ N U
      (nonempty_modulePullback_comp_iso_unit _ N (pullback.fst (cubeBase A σ) U.ι) htriv)⟩

end DCAG.Groupoids

end
