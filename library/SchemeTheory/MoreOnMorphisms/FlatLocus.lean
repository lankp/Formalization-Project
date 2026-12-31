/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/FlatLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Preliminaries.SheavesOfModules.AmplePowers.ModuleStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MoreOnFlatness.PureModules.FlatLocus
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Openness of the flat locus

## Main results

* `AlgebraicGeometry.isOpen_setOf_flatOverAt`: let `f : X ⟶ S` be locally of finite presentation and
  `F` a finitely presented quasi-coherent `𝒪_X`-module.  Then the set of points at which `F` is flat
  over `S` is open.
* `AlgebraicGeometry.flatOverAt_iff_of_iso`, `AlgebraicGeometry.isFlatOver_iff_of_iso`: flatness
  over `S` is invariant under isomorphisms of modules.
* `AlgebraicGeometry.flatOverAt_iff_flat_sectionsStalk`: `F` is flat over `S` at `x` if and only if
  its stalk is flat over the sections of `𝒪_S` on an affine open neighbourhood of `f x`.

## References

* [EGA IV, Theorem 11.3.1]
* [Stacks Project, Tag 0399](https://stacks.math.columbia.edu/tag/0399)
-/

@[expose] public section

open CategoryTheory RingedSpaceModuleAdjunction TopologicalSpace

universe u

namespace AlgebraicGeometry

noncomputable section

/-- Let `g : R → A` be a ring homomorphism.  Flatness over `R` is invariant under isomorphisms of
`A`-modules. -/
private theorem flat_compHom_iff_of_linearEquiv
    {R A M N : Type*} [CommRing R] [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (g : R →+* A) (e : M ≃ₗ[A] N) :
    (letI := Module.compHom M g; Module.Flat R M) ↔
      (letI := Module.compHom N g; Module.Flat R N) := by
  let _ := g.toAlgebra
  let _ := Module.compHom M g
  let _ := Module.compHom N g
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact Module.Flat.equiv_iff (e.restrictScalars R)

/-- Flatness over `S` at a point is invariant under isomorphisms of modules. -/
theorem flatOverAt_iff_of_iso
    {X S : Scheme.{u}} (f : X ⟶ S) {F G : X.Modules}
    (e : F ≅ G) (x : X) :
    IsFlatOverAt f.toLRSHom.toShHom F x ↔
      IsFlatOverAt f.toLRSHom.toShHom G x :=
  flat_compHom_iff_of_linearEquiv (M := F.presheaf.stalk x) (N := G.presheaf.stalk x)
    (f.stalkMap x).hom (DCAG.ModuleStalk.equivOfIso e x)

/-- Flatness over `S` is invariant under isomorphisms of modules. -/
theorem isFlatOver_iff_of_iso {X S : Scheme.{u}} (f : X ⟶ S) {F G : X.Modules} (e : F ≅ G) :
    IsFlatOver f.toLRSHom.toShHom F ↔ IsFlatOver f.toLRSHom.toShHom G :=
  forall_congr' (flatOverAt_iff_of_iso f e)

/-- Let `U` be an affine open of `S` with `f x ∈ U`.  Then `F` is flat over `S` at `x` if and only
if the stalk of `F` at `x` is flat over `Γ(S, U)`. -/
theorem flatOverAt_iff_flat_sectionsStalk
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    {U : S.Opens} (hU : IsAffineOpen U) (x : X) (hx : f x ∈ U) :
    IsFlatOverAt f.toLRSHom.toShHom F x ↔
      let M : PresheafOfModules.{u}
        (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) := F.val
      letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
        inferInstanceAs (Module (X.presheaf.stalk x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x))
      letI : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      letI : Module Γ(S, U) (F.presheaf.stalk x) :=
        Module.compHom _ (S.presheaf.germ U (f x) hx).hom
      Module.Flat Γ(S, U) (F.presheaf.stalk x) := by
  let _ : Algebra Γ(S, U) (S.presheaf.stalk (f x)) :=
    S.presheaf.algebra_section_stalk ⟨f x, hx⟩
  have : IsLocalization (hU.primeIdealOf ⟨f x, hx⟩).asIdeal.primeCompl
      (S.presheaf.stalk (f x)) := hU.isLocalization_stalk ⟨f x, hx⟩
  let M : PresheafOfModules.{u}
    (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) := F.val
  let _ : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    inferInstanceAs (Module (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x))
  let _ : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  let _ : Module Γ(S, U) (F.presheaf.stalk x) :=
    Module.compHom _ (S.presheaf.germ U (f x) hx).hom
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact Module.flat_iff_of_isLocalization (S.presheaf.stalk (f x))
    (hU.primeIdealOf ⟨f x, hx⟩).asIdeal.primeCompl (F.presheaf.stalk x)

/-- The restriction of a finitely presented module along an open immersion is finitely presented. -/
public theorem finitePresentation_restrict
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (F : Y.Modules) [F.IsFinitePresentation] :
    (F.restrict f).IsFinitePresentation := by
  have hF : F.IsFinitePresentation := inferInstance
  have hp := @DCAG.SheafOfModules.modulePullback_isFinitePresentation
    _ _ f.toLRSHom.toShHom F hF
  exact (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback f).app F).symm hp

/-- Let `A → B` be of finite presentation and `M` a finitely presented `B`-module.  Then the set of
primes at which the stalk of the sheaf of `M` is flat over `A` is open.  See also [SGA 1, IV 6.10],
[SGA 3, VIB 13.1]. -/
private theorem isOpen_flat_tilde_stalk
    {A B : CommRingCat.{u}} (φ : A ⟶ B) (M : ModuleCat.{u} B)
    (hφ : RingHom.FinitePresentation φ.hom) [Module.FinitePresentation B M] :
    IsOpen {q : PrimeSpectrum B |
      letI : Module A ((tilde M).presheaf.stalk q) :=
        Module.compHom _ φ.hom
      Module.Flat A ((tilde M).presheaf.stalk q)} := by
  algebraize [φ.hom]
  let _ : Module A M := Module.compHom M φ.hom
  have : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Algebra.FinitePresentation A B :=
    RingHom.finitePresentation_algebraMap.mp hφ
  have hO : IsOpen {q : PrimeSpectrum B |
      Module.Flat A (LocalizedModule.AtPrime q.asIdeal M)} :=
    Module.isOpen_setOf_flat_localizedModule_atPrime
  convert hO using 1
  ext q
  let _ : q.asIdeal.IsPrime := q.isPrime
  let _ : Module B ((tilde M).presheaf.stalk q) := inferInstance
  let _ : Module A ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
  have : IsScalarTower A B ((tilde M).presheaf.stalk q) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let e : LocalizedModule.AtPrime q.asIdeal M ≃ₗ[B] ((tilde M).presheaf.stalk q) :=
    IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap _ M) (tilde.toStalk M q).hom
  exact (Module.Flat.equiv_iff (e.restrictScalars A)).symm

/-- The map `Γ(S, U) → 𝒪_{S, p} → 𝒪_{Spec Γ(S, U), p}` for an affine open `U` is the localization
map. -/
theorem germ_fromSpec_stalkMap
    {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U)
    (p : Spec Γ(S, U)) (hp : hU.fromSpec p ∈ U) :
    S.presheaf.germ U (hU.fromSpec p) hp ≫ hU.fromSpec.stalkMap p =
      (Scheme.ΓSpecIso Γ(S, U)).inv ≫
        (Spec Γ(S, U)).presheaf.germ ⊤ p (by simp) := by
  rw [Scheme.Hom.germ_stalkMap, hU.fromSpec_app_self, Category.assoc]
  exact congrArg (fun t ↦ (Scheme.ΓSpecIso Γ(S, U)).inv ≫ t)
    ((Spec Γ(S, U)).presheaf.germ_res
      (eqToHom hU.fromSpec_preimage_self) p hp)

/-- Let `φ : Γ(S, U) ⟶ B`.  The map from `Γ(S, U)` to the local ring of `Spec B` at `q` induced by
`Spec B ⟶ S` is `φ` followed by the localization map. -/
theorem germ_spec_comp_stalkMap
    {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U)
    {B : CommRingCat.{u}} (φ : Γ(S, U) ⟶ B) (q : Spec B)
    (hq : (Spec.map φ ≫ hU.fromSpec) q ∈ U) :
    S.presheaf.germ U ((Spec.map φ ≫ hU.fromSpec) q) hq ≫
      (Spec.map φ ≫ hU.fromSpec).stalkMap q =
      φ ≫ (Scheme.ΓSpecIso B).inv ≫
        (Spec B).presheaf.germ ⊤ q (by simp) := by
  calc
    _ = (S.presheaf.germ U (hU.fromSpec (Spec.map φ q)) hq ≫
          hU.fromSpec.stalkMap (Spec.map φ q)) ≫
          (Spec.map φ).stalkMap q :=
      (congrArg (S.presheaf.germ U ((Spec.map φ ≫ hU.fromSpec) q) hq ≫ ·)
        (Scheme.Hom.stalkMap_comp ..)).trans (Category.assoc _ _ _).symm
    _ = ((Scheme.ΓSpecIso Γ(S, U)).inv ≫
          (Spec Γ(S, U)).presheaf.germ ⊤ (Spec.map φ q) (by simp)) ≫
          (Spec.map φ).stalkMap q := by
            rw [germ_fromSpec_stalkMap hU (Spec.map φ q) hq]
    _ = _ := by
      rw [Category.assoc, Scheme.Hom.germ_stalkMap]
      change (Scheme.ΓSpecIso Γ(S, U)).inv ≫
        (Spec.map φ).appTop ≫
          (Spec B).presheaf.germ ⊤ q (by simp) =
        φ ≫ (Scheme.ΓSpecIso B).inv ≫
          (Spec B).presheaf.germ ⊤ q (by simp)
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality φ, Category.assoc]

/-- Let `U` be an affine open of `S`, `φ : Γ(S, U) ⟶ B`, and `M` a `B`-module.  Then the sheaf of
`M` is flat over `S` at `q` if and only if its stalk is flat over `Γ(S, U)` by `φ`. -/
private lemma isFlatOverAt_tilde_iff {B : CommRingCat.{u}} {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) (φ : Γ(S, U) ⟶ B) (M : ModuleCat.{u} B) (q : Spec B) :
    IsFlatOverAt (Spec.map φ ≫ hU.fromSpec).toLRSHom.toShHom (tilde M) q ↔
      (letI : Module B ((tilde M).presheaf.stalk q) :=
         tilde.instModuleCarrierCarrierStalkAbPresheaf M q
       letI : Module Γ(S, U) ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
       Module.Flat Γ(S, U) ((tilde M).presheaf.stalk q)) := by
  have hx : (Spec.map φ ≫ hU.fromSpec) q ∈ U := by
    change (Spec.map φ q) ∈ hU.fromSpec ⁻¹ᵁ U
    rw [hU.fromSpec_preimage_self]
    trivial
  rw [flatOverAt_iff_flat_sectionsStalk (Spec.map φ ≫ hU.fromSpec) (tilde M) hU q hx]
  let N := ((tilde M).presheaf.stalk q)
  let _ : Module B N := tilde.instModuleCarrierCarrierStalkAbPresheaf M q
  let _ : Module ((Spec B).presheaf.stalk q) N :=
    AlgebraicGeometry.Scheme.Modules.moduleStalkPresheaf (tilde M) q
  let _ : Algebra B ((Spec B).presheaf.stalk q) := StructureSheaf.stalkAlgebra B q
  have hB (b : B) (m : N) : (algebraMap B ((Spec B).presheaf.stalk q) b) • m = b • m := rfl
  have hr : S.presheaf.germ U ((Spec.map φ ≫ hU.fromSpec) q) hx ≫
      (Spec.map φ ≫ hU.fromSpec).stalkMap q =
        φ ≫ CommRingCat.ofHom (algebraMap B ((Spec B).presheaf.stalk q)) :=
    (germ_spec_comp_stalkMap hU φ q hx).trans (by ext; rfl)
  let _ : Module (S.presheaf.stalk ((Spec.map φ ≫ hU.fromSpec) q)) N :=
    Module.compHom N ((Spec.map φ ≫ hU.fromSpec).stalkMap q).hom
  have hmodule : Module.compHom N (S.presheaf.germ U _ hx).hom = Module.compHom N φ.hom := by
    refine Module.ext' _ _ fun a m ↦ ?_
    change ((Spec.map φ ≫ hU.fromSpec).stalkMap q).hom ((S.presheaf.germ U _ hx).hom a) • m =
      (φ.hom a) • m
    rw [← hB]
    exact congrArg (· • m) (congrArg (fun t : Γ(S, U) ⟶ (Spec B).presheaf.stalk q ↦ t a) hr)
  exact Iff.of_eq (congrArg (fun h ↦ @Module.Flat Γ(S, U) N _ _ h) hmodule)

/-- Let `U` be an affine open of `S`, `φ : Γ(S, U) ⟶ B` of finite presentation, and `F` a finitely
presented quasi-coherent module on `Spec B`.  Then the set of points at which `F` is flat over `S`
is open. -/
private theorem isOpen_flatOverAt_spec
    {B : CommRingCat.{u}} {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) (φ : Γ(S, U) ⟶ B)
    (hφ : RingHom.FinitePresentation φ.hom)
    (F : (Spec B).Modules) [F.IsQuasicoherent] [F.IsFinitePresentation] :
    IsOpen {q : Spec B |
      IsFlatOverAt (Spec.map φ ≫ hU.fromSpec).toLRSHom.toShHom F q} := by
  have : Module.FinitePresentation B ((modulesSpecToSheaf.obj F).presheaf.obj (.op ⊤)) :=
    finitePresentation_sections_of_affine F
  convert! isOpen_flat_tilde_stalk φ ((modulesSpecToSheaf.obj F).presheaf.obj (.op ⊤)) hφ using 1
  ext q
  exact (flatOverAt_iff_of_iso _ (asIso F.fromTildeΓ).symm q).trans
    (isFlatOverAt_tilde_iff hU φ _ q)

/-- Let `f : X ⟶ S` be locally of finite presentation and `F` a finitely presented quasi-coherent
`𝒪_X`-module. Then the set of points at which `F` is flat over `S` is open.  See also [EGA IV,
15.4.1]. -/
@[stacks 0399, ega "IV 11.3.1" "U open"]
public theorem isOpen_setOf_flatOverAt
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFinitePresentation] :
    IsOpen {x : X | IsFlatOverAt f.toLRSHom.toShHom F x} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f x) trivial
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U) (x := x) hxU
  let j : Spec Γ(X, V) ⟶ X := hV.fromSpec
  have : IsOpenImmersion j := hV.isOpenImmersion_fromSpec
  have : (F.restrict j).IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j F
  have : (F.restrict j).IsFinitePresentation := finitePresentation_restrict j F
  have hO : IsOpen {q : Spec Γ(X, V) |
      IsFlatOverAt (j ≫ f).toLRSHom.toShHom (F.restrict j) q} := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU]
    exact isOpen_flatOverAt_spec hU _ (f.finitePresentation_appLE hU hV hVU) _
  have heq : {q : Spec Γ(X, V) | IsFlatOverAt (j ≫ f).toLRSHom.toShHom (F.restrict j) q} =
      j ⁻¹' {y : X | IsFlatOverAt f.toLRSHom.toShHom F y} :=
    Set.ext fun q ↦ isFlatOverAt_restrict_iff j f F q
  obtain ⟨q, rfl⟩ : x ∈ Set.range j := hV.range_fromSpec.symm ▸ hxV
  exact ⟨_, Set.image_preimage_subset _ _, j.isOpenEmbedding.isOpenMap _ (heq ▸ hO), q, hx, rfl⟩

end

end AlgebraicGeometry
