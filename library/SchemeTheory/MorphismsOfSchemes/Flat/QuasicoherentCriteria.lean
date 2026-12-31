/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/QuasicoherentCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Flat.Localization
public import Preliminaries.CommutativeAlgebra.Flat.FlatAtPointCriteria
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.MorphismsOfSchemes.RingHomPropertyCovers
import SchemeTheory.MoreOnFlatness.PureModules.FlatLocus

/-!
# Flatness of a quasi-coherent module over a scheme

* `AlgebraicGeometry.isFlatOver_tfae`: flatness of a quasi-coherent module over the target of a
  morphism of schemes is flatness of its sections over all compatible affine opens, and can be
  checked on open covers and on affine open covers.

## References

* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

noncomputable section

/-- For a ring map `φ : A ⟶ B`, a `B`-module `M` and a prime `q` of `B`, the stalk of `M^~` at `q`
is flat over `A` if and only if the localization `M_q` is. -/
theorem flat_tilde_stalk_iff_localizedModule
    {A B : CommRingCat.{u}} (φ : A ⟶ B) (M : ModuleCat.{u} B)
    (q : Spec B) :
    let N := (tilde M).presheaf.stalk q
    let : q.asIdeal.IsPrime := q.2
    let : Algebra A B := φ.hom.toAlgebra
    let : Module B N :=
      AlgebraicGeometry.tilde.instModuleCarrierCarrierStalkAbPresheaf M q
    let : Module A N := Module.compHom N φ.hom
    let : Module A (LocalizedModule q.asIdeal.primeCompl (↑M)) :=
      Module.compHom _ φ.hom
    Module.Flat A N ↔ Module.Flat A (LocalizedModule q.asIdeal.primeCompl (↑M)) := by
  let N := (tilde M).presheaf.stalk q
  let : q.asIdeal.IsPrime := q.2
  let : Algebra A B := φ.hom.toAlgebra
  let : Module A (↑M) := Module.compHom (↑M) φ.hom
  let : Module B N :=
    AlgebraicGeometry.tilde.instModuleCarrierCarrierStalkAbPresheaf M q
  let : Module A N := Module.compHom N φ.hom
  let : Module A (LocalizedModule q.asIdeal.primeCompl (↑M)) :=
    Module.compHom _ φ.hom
  let f := AlgebraicGeometry.tilde.toStalk M q
  let : IsLocalizedModule q.asIdeal.primeCompl f.hom := by
    open AlgebraicGeometry.tilde in
    exact instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk
      M q
  let : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower A B (LocalizedModule q.asIdeal.primeCompl M) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.Flat.equiv_iff
    ((IsLocalizedModule.iso q.asIdeal.primeCompl f.hom).symm.restrictScalars A)

/-- On the spectrum of `Γ(S, U)`, the germ of a section over `U` corresponds to its germ as a global
section. -/
private theorem germ_fromSpec_stalkMap
    {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U)
    (p : Spec Γ(S, U)) (hp : hU.fromSpec p ∈ U) :
    S.presheaf.germ U (hU.fromSpec p) hp ≫ hU.fromSpec.stalkMap p =
      (Scheme.ΓSpecIso Γ(S, U)).inv ≫
        (Spec Γ(S, U)).presheaf.germ ⊤ p (TopologicalSpace.Opens.mem_top _) := by
  rw [Scheme.Hom.germ_stalkMap, hU.fromSpec_app_self, Category.assoc]
  exact congrArg (fun t => (Scheme.ΓSpecIso Γ(S, U)).inv ≫ t)
    ((Spec Γ(S, U)).presheaf.germ_res
      (eqToHom hU.fromSpec_preimage_self) p hp)

/-- For a ring map `φ : Γ(S, U) ⟶ B`, the germ of a section over `U` is sent to the germ at `q` of
its image in `B`. -/
private theorem germ_spec_comp_stalkMap
    {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U)
    {B : CommRingCat.{u}} (φ : Γ(S, U) ⟶ B) (q : Spec B)
    (hq : (Spec.map φ ≫ hU.fromSpec) q ∈ U) :
    S.presheaf.germ U ((Spec.map φ ≫ hU.fromSpec) q) hq ≫
      (Spec.map φ ≫ hU.fromSpec).stalkMap q =
      φ ≫ (Scheme.ΓSpecIso B).inv ≫
        (Spec B).presheaf.germ ⊤ q (TopologicalSpace.Opens.mem_top _) := by
  calc
    _ = (S.presheaf.germ U (hU.fromSpec (Spec.map φ q)) hq ≫
          hU.fromSpec.stalkMap (Spec.map φ q)) ≫
          (Spec.map φ).stalkMap q :=
            (congrArg (S.presheaf.germ U _ hq ≫ ·) (Scheme.Hom.stalkMap_comp _ _ q)).trans
              (Category.assoc _ _ _).symm
    _ = ((Scheme.ΓSpecIso Γ(S, U)).inv ≫
          (Spec Γ(S, U)).presheaf.germ ⊤ (Spec.map φ q) (TopologicalSpace.Opens.mem_top _)) ≫
          (Spec.map φ).stalkMap q := by
            rw [germ_fromSpec_stalkMap hU (Spec.map φ q) hq]
    _ = _ := by
      rw [Category.assoc, Scheme.Hom.germ_stalkMap]
      change (Scheme.ΓSpecIso Γ(S, U)).inv ≫
        (Spec.map φ).appTop ≫
          (Spec B).presheaf.germ ⊤ q (TopologicalSpace.Opens.mem_top _) =
        φ ≫ (Scheme.ΓSpecIso B).inv ≫
          (Spec B).presheaf.germ ⊤ q (TopologicalSpace.Opens.mem_top _)
      calc
        _ = ((Scheme.ΓSpecIso Γ(S, U)).inv ≫ (Spec.map φ).appTop) ≫
            (Spec B).presheaf.germ ⊤ q (TopologicalSpace.Opens.mem_top _) := by
              rw [Category.assoc]
        _ = (φ ≫ (Scheme.ΓSpecIso B).inv) ≫
            (Spec B).presheaf.germ ⊤ q (TopologicalSpace.Opens.mem_top _) :=
              congrArg (fun t => t ≫ (Spec B).presheaf.germ ⊤ q (TopologicalSpace.Opens.mem_top _))
                (Scheme.ΓSpecIso_inv_naturality φ).symm
        _ = _ := Category.assoc _ _ _

/-- For an affine open `V` with `f x ∈ V`, a module is flat over `S` at `x` if and only if its stalk
at `x` is flat over `Γ(S, V)`. -/
private theorem isFlatOverAt_iff_flat_sectionsStalk
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    {V : S.Opens} (hV : IsAffineOpen V) (x : X) (hx : f x ∈ V) :
    IsFlatOverAt f.toLRSHom.toShHom F x ↔
      let M : PresheafOfModules.{u}
        (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) := F.val
      let : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
        inferInstanceAs (Module (X.presheaf.stalk x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x))
      let : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
        Module.compHom _ (f.stalkMap x).hom
      let : Module Γ(S, V) (F.presheaf.stalk x) :=
        Module.compHom _ (S.presheaf.germ V (f x) hx).hom
      Module.Flat Γ(S, V) (F.presheaf.stalk x) := by
  let : Algebra Γ(S, V) (S.presheaf.stalk (f x)) :=
    S.presheaf.algebra_section_stalk ⟨f x, hx⟩
  let : IsLocalization (hV.primeIdealOf ⟨f x, hx⟩).asIdeal.primeCompl
      (S.presheaf.stalk (f x)) := hV.isLocalization_stalk ⟨f x, hx⟩
  let M : PresheafOfModules.{u}
    (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) := F.val
  let : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    inferInstanceAs (Module (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.presheaf x))
  let : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  let : Module Γ(S, V) (F.presheaf.stalk x) :=
    Module.compHom _ (S.presheaf.germ V (f x) hx).hom
  let : IsScalarTower Γ(S, V) (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.flat_iff_of_isLocalization (S.presheaf.stalk (f x))
    (hV.primeIdealOf ⟨f x, hx⟩).asIdeal.primeCompl (F.presheaf.stalk x)

/-- For an affine open `V` of `S`, a point `q` of `Spec B` and a ring map `φ : Γ(S, V) ⟶ B`, the map
from `Γ(S, V)` to the local ring of `Spec B` at `q` through the local ring of `S` at the image of
`q` is the one through `B`. -/
private lemma germ_comp_stalkMap_specMap_comp_fromSpec
    {B : CommRingCat.{u}} {S : Scheme.{u}} {V : S.Opens} (hV : IsAffineOpen V) (φ : Γ(S, V) ⟶ B)
    (q : Spec B) (hx : (Spec.map φ ≫ hV.fromSpec) q ∈ V) (a : Γ(S, V)) :
    let : Algebra B ((Spec B).presheaf.stalk q) := StructureSheaf.stalkAlgebra B q
    ((Spec.map φ ≫ hV.fromSpec).stalkMap q).hom ((S.presheaf.germ V _ hx).hom a) =
      algebraMap B ((Spec B).presheaf.stalk q) (φ.hom a) := by
  let : Algebra B ((Spec B).presheaf.stalk q) := StructureSheaf.stalkAlgebra B q
  have h := congrArg (fun t : Γ(S, V) ⟶ (Spec B).presheaf.stalk q => t a)
    (germ_spec_comp_stalkMap hV φ q hx)
  exact h

/-- Flatness at `q` of a quasi-coherent module on `Spec B` over an affine open `V` of `S` is
flatness over `Γ(S, V)` of the stalk of the associated module. -/
private theorem isFlatOverAt_iff_flat_localizedSections
    {B : CommRingCat.{u}} {S : Scheme.{u}} {V : S.Opens}
    (hV : IsAffineOpen V) (φ : Γ(S, V) ⟶ B)
    (F : (Spec B).Modules) [F.IsQuasicoherent] (q : Spec B) :
    IsFlatOverAt (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom F q ↔
      let M := (modulesSpecToSheaf.obj F).presheaf.obj (.op ⊤)
      let : Module B ((tilde M).presheaf.stalk q) :=
        AlgebraicGeometry.tilde.instModuleCarrierCarrierStalkAbPresheaf M q
      let : Module Γ(S, V) ((tilde M).presheaf.stalk q) :=
        Module.compHom _ φ.hom
      Module.Flat Γ(S, V) ((tilde M).presheaf.stalk q) := by
  let M := (modulesSpecToSheaf.obj F).presheaf.obj (.op ⊤)
  let e : F ≅ tilde M := (asIso F.fromTildeΓ).symm
  let : Module B ((tilde M).presheaf.stalk q) :=
    AlgebraicGeometry.tilde.instModuleCarrierCarrierStalkAbPresheaf M q
  let : Module Γ(S, V) ((tilde M).presheaf.stalk q) :=
    Module.compHom _ φ.hom
  change IsFlatOverAt
      (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom F q ↔
    Module.Flat Γ(S, V) ((tilde M).presheaf.stalk q)
  have hx : (Spec.map φ ≫ hV.fromSpec) q ∈ V :=
    hV.fromSpec_preimage_self.ge (show Spec.map φ q ∈ (⊤ : (Spec _).Opens) from trivial)
  rw [isFlatOverAt_iff_of_moduleIso (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom e q,
    isFlatOverAt_iff_flat_sectionsStalk (Spec.map φ ≫ hV.fromSpec) (tilde M) hV q hx]
  let N := (tilde M).presheaf.stalk q
  let : Module ((Spec B).presheaf.stalk q) N :=
    AlgebraicGeometry.Scheme.Modules.moduleStalkPresheaf (tilde M) q
  let moduleS : Module (S.presheaf.stalk ((Spec.map φ ≫ hV.fromSpec) q)) N :=
    Module.compHom N ((Spec.map φ ≫ hV.fromSpec).stalkMap q).hom
  let moduleLeft : Module Γ(S, V) N := Module.compHom N (S.presheaf.germ V _ hx).hom
  let moduleRight : Module Γ(S, V) N := Module.compHom N φ.hom
  have hmodule : moduleLeft = moduleRight := by
    refine Module.ext' _ _ fun a m => ?_
    exact congrArg (· • m) (germ_comp_stalkMap_specMap_comp_fromSpec hV φ q hx a)
  change @Module.Flat Γ(S, V) N _ _ moduleLeft ↔ @Module.Flat Γ(S, V) N _ _ moduleRight
  rw [hmodule]

/-- A quasi-coherent module on `Spec B` is flat over `S` at `q` if and only if the localization of
its global sections at `q` is flat over `Γ(S, V)`. -/
private theorem isFlatOverAt_iff_flat_localizedSectionsAtPrime
    {B : CommRingCat.{u}} {S : Scheme.{u}} {V : S.Opens}
    (hV : IsAffineOpen V) (φ : Γ(S, V) ⟶ B)
    (F : (Spec B).Modules) [F.IsQuasicoherent] (q : Spec B) :
    IsFlatOverAt (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom F q ↔
      let _hq : q.asIdeal.IsPrime := q.2
      let M := (modulesSpecToSheaf.obj F).presheaf.obj (.op ⊤)
      let : Algebra Γ(S, V) B := φ.hom.toAlgebra
      let : Module Γ(S, V) (↑M) := Module.compHom _ φ.hom
      let : Module Γ(S, V)
        (LocalizedModule q.asIdeal.primeCompl (↑M)) := Module.compHom _ φ.hom
      Module.Flat Γ(S, V)
        (LocalizedModule q.asIdeal.primeCompl (↑M)) := by
  let _hq : q.asIdeal.IsPrime := q.2
  let M := (modulesSpecToSheaf.obj F).presheaf.obj (.op ⊤)
  let : Algebra Γ(S, V) B := φ.hom.toAlgebra
  let : Module Γ(S, V) (↑M) := Module.compHom _ φ.hom
  let : Module Γ(S, V)
      (LocalizedModule q.asIdeal.primeCompl (↑M)) := Module.compHom _ φ.hom
  rw [isFlatOverAt_iff_flat_localizedSections hV φ F q]
  exact flat_tilde_stalk_iff_localizedModule φ M q

/-- For an `R`-algebra `A`, the localizations of an `A`-module flat over `R` are flat over `R`. -/
private theorem flat_localizedModule_of_flat
    {R A M : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (T : Submonoid A) [Module.Flat R M] :
    let : Module R (LocalizedModule T M) :=
      Module.compHom _ (algebraMap R A)
    Module.Flat R (LocalizedModule T M) := by
  let : Module R (LocalizedModule T M) :=
    Module.compHom _ (algebraMap R A)
  let g := LocalizedModule.mkLinearMap T M
  let : SMul R (LocalizedModule T M) :=
    SMul.comp (LocalizedModule T M) (algebraMap R A)
  let : IsScalarTower R A (LocalizedModule T M) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.Flat.of_isLocalizedModule_of_tower T g

/-- For an `A`-algebra `B`, a `B`-module is flat over `A` if and only if its localizations at the
maximal ideals of `B` are. -/
private theorem flat_iff_localized_maximal
    {A B M : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    Module.Flat A M ↔
      ∀ (P : Ideal B) (_ : P.IsMaximal),
        let : Module A (LocalizedModule P.primeCompl M) :=
          Module.compHom _ (algebraMap A B)
        Module.Flat A (LocalizedModule P.primeCompl M) := by
  refine ⟨fun _ P hP => flat_localizedModule_of_flat P.primeCompl, fun h => ?_⟩
  refine Module.flat_of_isLocalized_maximal B M (fun P _ => LocalizedModule P.primeCompl M)
    (fun P _ => LocalizedModule.mkLinearMap P.primeCompl M) fun P hP => ?_
  have hmodule : Module.compHom (LocalizedModule P.primeCompl M) (algebraMap A B) =
      (inferInstance : Module A (LocalizedModule P.primeCompl M)) :=
    Module.ext' _ _ fun a m => algebraMap_smul B a m
  have hP' := h P hP
  dsimp only at hP'
  rwa [hmodule] at hP'

/-- A quasi-coherent module on `Spec B` is flat over an affine open `V` of `S` if and only if its
global sections are flat over `Γ(S, V)`. -/
private theorem isFlatOver_spec_iff_flat_sections
    {B : CommRingCat.{u}} {S : Scheme.{u}} {V : S.Opens}
    (hV : IsAffineOpen V) (φ : Γ(S, V) ⟶ B)
    (F : (Spec B).Modules) [F.IsQuasicoherent] :
    IsFlatOver (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom F ↔
      let M := (modulesSpecToSheaf.obj F).presheaf.obj (.op ⊤)
      let : Algebra Γ(S, V) B := φ.hom.toAlgebra
      let : Module Γ(S, V) (↑M) := Module.compHom _ φ.hom
      Module.Flat Γ(S, V) (↑M) := by
  let M := (modulesSpecToSheaf.obj F).presheaf.obj (.op ⊤)
  let : Algebra Γ(S, V) B := φ.hom.toAlgebra
  let : Module Γ(S, V) (↑M) := Module.compHom _ φ.hom
  let : IsScalarTower (Γ(S, V)) B (↑M) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hloc := flat_iff_localized_maximal
    (A := Γ(S, V)) (B := B) (M := (↑M))
  refine ⟨fun h => hloc.mpr fun P hP => ?_, fun h q => ?_⟩
  · exact (isFlatOverAt_iff_flat_localizedSectionsAtPrime hV φ F ⟨P, hP.isPrime⟩).mp (h _)
  · let : q.asIdeal.IsPrime := q.2
    have : Module.Flat Γ(S, V) M := h
    exact (isFlatOverAt_iff_flat_localizedSectionsAtPrime hV φ F q).mpr
      (flat_localizedModule_of_flat (R := Γ(S, V)) (M := M) q.asIdeal.primeCompl)

/-- For an affine open `U`, an element of `Γ(X, U)` is recovered from its image in the sections of
`X` over the image of `Spec Γ(X, U)`. -/
private lemma map_appIso_inv_ΓSpecIso_inv {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (hImage : U = hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)) (a : Γ(X, U)) :
    X.presheaf.map (eqToHom hImage).op
      ((hU.fromSpec.appIso (⊤ : (Spec Γ(X, U)).Opens)).inv
        ((Scheme.ΓSpecIso Γ(X, U)).inv a)) = a := by
  let j := hU.fromSpec
  have hpreEq : j ⁻¹ᵁ U = ⊤ := by simp [j]
  have hpre : ⊤ ≤ j ⁻¹ᵁ U := le_of_eq hpreEq.symm
  have hAEq : X.presheaf.map (eqToHom hImage).op ≫ (Scheme.ΓSpecIso Γ(X, U)).inv =
      (j.appIso (⊤ : (Spec Γ(X, U)).Opens)).hom := by
    simp only [Scheme.Hom.appIso_hom']
    have hAppLE : j.appLE U ⊤ hpre =
        (Scheme.ΓSpecIso Γ(X, U)).inv := by
      change j.app U ≫
        (Spec Γ(X, U)).presheaf.map (homOfLE hpre).op = _
      rw [hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp, ← op_comp]
      have hcomp : homOfLE hpre ≫ eqToHom hpreEq = 𝟙 _ := Subsingleton.elim _ _
      rw [hcomp]
      simp
    rw [← hAppLE]
    exact hU.fromSpec.map_appLE' (V := ⊤) (by rw [← hImage]; exact hpre) hImage
  have hAEq' : X.presheaf.map (eqToHom hImage).op =
      (j.appIso (⊤ : (Spec Γ(X, U)).Opens)).hom ≫ (Scheme.ΓSpecIso Γ(X, U)).hom := by
    rw [← hAEq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [j, hAEq', ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]

/-- For an affine open `U` of `X`, the sections over `U` of a module on `X` and the global sections
of its restriction to `Spec Γ(X, U)` are flat over a ring `A` with a map to `Γ(X, U)` at the same
time. -/
private theorem flat_restrictAppIso
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {A : CommRingCat.{u}} (φ : A ⟶ Γ(X, U)) (F : X.Modules) :
    let j := hU.fromSpec
    let G := F.restrict j
    let M := (modulesSpecToSheaf.obj G).presheaf.obj (.op ⊤)
    let : Module A M := Module.compHom _ φ.hom
    let : Module A Γ(F, U) := Module.compHom _ φ.hom
    Module.Flat A M ↔ Module.Flat A Γ(F, U) := by
  let j := hU.fromSpec
  let : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  let G := F.restrict j
  let M := (modulesSpecToSheaf.obj G).presheaf.obj (.op ⊤)
  let : Module A M := Module.compHom _ φ.hom
  let : Module A Γ(F, U) := Module.compHom _ φ.hom
  let : Module A Γ(G, ⊤) := Module.compHom _ φ.hom
  have hrange : j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U := by
    apply Opens.ext
    rw [Scheme.Hom.coe_image, Opens.coe_top, Set.image_univ, hU.range_fromSpec]
  let e : Γ(G, ⊤) ≅ Γ(F, U) :=
    F.restrictAppIso j ⊤ ≪≫ F.presheaf.mapIso (eqToIso hrange).symm.op
  have hsmul (a : A) (m : Γ(G, ⊤)) : e.hom (a • m) = a • e.hom m := by
    let r : Γ(Spec Γ(X, U), ⊤) := (Scheme.ΓSpecIso Γ(X, U)).inv (φ.hom a)
    have hs := congrArg (F.presheaf.map (eqToHom hrange.symm).op)
      (Scheme.Modules.smul_restrictAppIso_hom_apply j F ⊤ r m)
    have hmap := F.val.map_smul (eqToHom hrange.symm).op
      ((j.appIso (⊤ : (Spec Γ(X, U)).Opens)).inv r) ((F.restrictAppIso j ⊤).hom m)
    exact (hs.trans hmap).trans (congrArg (fun s : Γ(X, U) => s • (e.hom m : Γ(F, U)))
      (map_appIso_inv_ΓSpecIso_inv hU hrange.symm (φ.hom a)))
  exact Module.Flat.equiv_iff
    { e.addCommGroupIsoToAddEquiv with map_smul' := hsmul : Γ(G, ⊤) ≃ₗ[A] Γ(F, U) }

/-- If the sections of `F` over an affine open `U` are flat over the ring of an affine open `V` with
`U ⊆ f⁻¹(V)`, then `F` is flat over `S` at every point of `U`. -/
private theorem isFlatOverAt_of_flat_sections
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V)
    (h : let : Module Γ(S, V) Γ(F, U) := Module.compHom Γ(F, U) (f.appLE V U hUV).hom
      Module.Flat Γ(S, V) Γ(F, U))
    {x : X} (hx : x ∈ U) : IsFlatOverAt f.toLRSHom.toShHom F x := by
  let j := hU.fromSpec
  let φ : Γ(S, V) ⟶ Γ(X, U) := f.appLE V U hUV
  have hj : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  let G := F.restrict j
  have : G.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j F
  have hjf : Spec.map φ ≫ hV.fromSpec = j ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV
  let : Module Γ(S, V) Γ(F, U) := Module.compHom _ φ.hom
  have hM := (flat_restrictAppIso hU φ F).mpr h
  have hG := (isFlatOver_spec_iff_flat_sections hV φ G).mpr hM
  obtain ⟨q, hq⟩ : x ∈ Set.range j := by rw [hU.range_fromSpec]; exact hx
  have hG' : IsFlatOverAt (j ≫ f).toLRSHom.toShHom G q := by
    simpa only [← hjf] using hG q
  have hxflat := (AlgebraicGeometry.isFlatOverAt_restrict_iff j f F q).mp hG'
  simpa [hq] using hxflat

/-- A quasi-coherent module is flat over `S` if and only if its sections over every affine open `U`
are flat over the sections of `S` over every affine open that contains the image of `U`. -/
private theorem isFlatOver_iff_affineSections
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent] :
    IsFlatOver f.toLRSHom.toShHom F ↔
      ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : S.Opens) (_ : IsAffineOpen V)
        (hUV : U ≤ f ⁻¹ᵁ V),
        let : Module Γ(S, V) Γ(F, U) :=
          Module.compHom Γ(F, U) (f.appLE V U hUV).hom
        Module.Flat Γ(S, V) Γ(F, U) := by
  constructor
  · intro h U hU V hV hUV
    let j := hU.fromSpec
    let φ : Γ(S, V) ⟶ Γ(X, U) := f.appLE V U hUV
    have hj : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
    let G := F.restrict j
    have : G.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j F
    have hjf : Spec.map φ ≫ hV.fromSpec = j ≫ f :=
      IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV
    have hG : IsFlatOver
        (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom G := by
      intro q
      have hq := (AlgebraicGeometry.isFlatOverAt_restrict_iff j f F q).mpr (h (j q))
      change IsFlatOverAt
        (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom G q
      simpa only [← hjf] using hq
    have hM := (isFlatOver_spec_iff_flat_sections hV φ G).mp hG
    let : Module Γ(S, V) Γ(F, U) := Module.compHom _ φ.hom
    exact (flat_restrictAppIso hU φ F).mp hM
  · intro h x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (f x)) isOpen_univ
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxV
        (V.2.preimage f.continuous)
    exact isFlatOverAt_of_flat_sections f F hU hV hUV (h U hU V hV hUV) hxU

/-- For opens `U` of `X` over `V` of `S`, the stalk map of `f` restricted to `U` and `V` is that of
`U ⟶ X ⟶ S`, after the isomorphism of the local rings of `V` and `S`. -/
private lemma ι_comp_stalkMap_resLEStalkMap {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens}
    {V : S.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (w : U.toScheme) :
    (Scheme.Hom.resLEStalkMap f hUV w).hom.left ≫ (U.ι ≫ f).stalkMap w =
      (f.resLE V U hUV).stalkMap w := by
  let q := Scheme.Hom.resLEStalkMap f hUV w
  have hr : q.hom.right ≫ U.ι.stalkMap w = 𝟙 _ := by
    change (U.stalkIso w).hom ≫ U.ι.stalkMap w = 𝟙 _
    have h0 := (U.stalkIso w).hom_inv_id
    rwa [Scheme.Opens.stalkIso_inv U w] at h0
  have hsquare : q.hom.left ≫ f.stalkMap (U.ι w) = (f.resLE V U hUV).stalkMap w ≫ q.hom.right :=
    q.hom.w
  rw [Scheme.Hom.stalkMap_comp]
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ U.ι.stalkMap w) hsquare).trans <|
    (Category.assoc _ _ _).trans <| (congrArg ((f.resLE V U hUV).stalkMap w ≫ ·) hr).trans
      (Category.comp_id _)

/-- The restriction of a module to an open `U` over `V` is flat over `V` at a point if and only if
the module is flat over `S` at this point. -/
private theorem isFlatOverAt_iff_resLE
    {X S : Scheme.{u}} {f : X ⟶ S} (F : X.Modules)
    (U : X.Opens) (V : S.Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (w : U.toScheme) :
    IsFlatOverAt
      (f.resLE V U hUV).toLRSHom.toShHom (F.restrict U.ι) w ↔
    IsFlatOverAt f.toLRSHom.toShHom F (U.ι w) := by
  let g := f.resLE V U hUV
  let x : X := U.ι w
  let y : V.toScheme := g w
  let R := V.toScheme.presheaf.stalk y
  let T := S.presheaf.stalk (f x)
  let M := (F.restrict U.ι).presheaf.stalk w
  let q := Scheme.Hom.resLEStalkMap f hUV w
  have : IsIso q.hom.left := by infer_instance
  let e : R ≃+* T := (asIso q.hom.left).commRingCatIsoToRingEquiv
  let : Algebra R T := e.toRingHom.toAlgebra
  let ea : R ≃ₐ[R] T := AlgEquiv.ofRingEquiv (f := e) (by intro r; rfl)
  let : IsLocalization (IsUnit.submonoid R) T :=
    IsLocalization.isLocalization_of_algEquiv (M := IsUnit.submonoid R) ea
  let : Module (U.toScheme.presheaf.stalk w) M :=
    AlgebraicGeometry.Scheme.Modules.moduleStalkPresheaf (F.restrict U.ι) w
  let : Module T M := Module.compHom _ ((U.ι ≫ f).stalkMap w).hom
  let : Module R M := Module.compHom _ (g.stalkMap w).hom
  have hcomp (r : R) : ((U.ι ≫ f).stalkMap w).hom (e r) = (g.stalkMap w).hom r :=
    congrArg (fun k => k r) (ι_comp_stalkMap_resLEStalkMap f hUV w)
  let : IsScalarTower R T M := IsScalarTower.of_algebraMap_smul fun r m =>
    congrArg (· • m) (hcomp r)
  exact (Module.flat_iff_of_isLocalization T (IsUnit.submonoid R) M).symm.trans
    (AlgebraicGeometry.isFlatOverAt_restrict_iff U.ι f F w)

/-- **Stacks 01U4.** For a morphism of schemes `f : X ⟶ S` and a quasi-coherent module `F` on `X`,
the following are equivalent:
1. `F` is flat over `S`;
2. for all affine opens `U` of `X` and `V` of `S` with `U ⊆ f⁻¹(V)`, the sections `Γ(F, U)` are flat
over `Γ(S, V)`;
3. there are an open cover of `S` and, for each member `V`, an open cover of `f⁻¹(V)` such that the
restriction of `F` to each member is flat over `V`;
4. there are an affine open cover of `S` and, for each member `V`, an affine open cover of `f⁻¹(V)`
such that `Γ(F, U)` is flat over `Γ(S, V)` for each member `U`. -/
@[stacks 01U4 "flatness characterization"]
public theorem isFlatOver_tfae {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [F.IsQuasicoherent] :
    List.TFAE [
      IsFlatOver f.toLRSHom.toShHom F,
      ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : S.Opens) (_ : IsAffineOpen V)
        (hUV : U ≤ f ⁻¹ᵁ V),
        let : Module Γ(S, V) Γ(F, U) :=
          Module.compHom Γ(F, U) (f.appLE V U hUV).hom
        Module.Flat Γ(S, V) Γ(F, U),
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            ∀ i, IsFlatOver
              (f.resLE (V j) (U i) ((le_iSup U i).trans hU.le)).toLRSHom.toShHom
              (F.restrict (U i).ι),
      ∃ (J : Type u) (V : J → S.Opens),
        IsOpenCover V ∧
          (∀ j, IsAffineOpen (V j)) ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            (∀ i, IsAffineOpen (U i)) ∧
              ∀ i,
                let hUV : U i ≤ f ⁻¹ᵁ V j := (le_iSup U i).trans hU.le
                let : Module Γ(S, V j) Γ(F, U i) :=
                  Module.compHom Γ(F, U i) (f.appLE (V j) (U i) hUV).hom
                Module.Flat Γ(S, V j) Γ(F, U i)] := by
  tfae_have 1 ↔ 2 := isFlatOver_iff_affineSections f F
  tfae_have 1 → 3 := fun h => ⟨S.affineOpens, fun V => V.1,
    IsOpenCover.mk (iSup_affineOpens_eq_top S), fun V =>
      ⟨{U : X.affineOpens // U.1 ≤ f ⁻¹ᵁ V.1}, fun U => U.1.1, (f ⁻¹ᵁ V.1).iSup_affineOpens_le_eq,
        fun U w => (isFlatOverAt_iff_resLE F U.1.1 V.1 U.2 w).mpr (h _)⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨J, V, hV, hdata⟩ x
    obtain ⟨j, hxV⟩ := hV.exists_mem (f x)
    obtain ⟨I, U, hU, hflat⟩ := hdata j
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i by rw [hU]; exact hxV)
    let w : (U i).toScheme := ⟨x, hxi⟩
    have hUV : U i ≤ f ⁻¹ᵁ V j := (le_iSup U i).trans hU.le
    exact (isFlatOverAt_iff_resLE F (U i) (V j) hUV w).mp (hflat i w)
  tfae_have 2 → 4 := fun h => ⟨S.affineOpens, fun V => V.1,
    IsOpenCover.mk (iSup_affineOpens_eq_top S), fun V => V.2, fun V =>
      ⟨{U : X.affineOpens // U.1 ≤ f ⁻¹ᵁ V.1}, fun U => U.1.1, (f ⁻¹ᵁ V.1).iSup_affineOpens_le_eq,
        fun U => U.1.2, fun U => h U.1.1 U.1.2 V.1 V.2 U.2⟩⟩
  tfae_have 4 → 1 := by
    rintro ⟨J, V, hVcover, hVaff, hdata⟩ x
    obtain ⟨j, hxV⟩ := hVcover.exists_mem (f x)
    obtain ⟨I, U, hU, hUaff, hsections⟩ := hdata j
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i by rw [hU]; exact hxV)
    exact isFlatOverAt_of_flat_sections f F (hUaff i) (hVaff j)
      ((le_iSup U i).trans hU.le) (hsections i) hxi
  tfae_finish

end

end AlgebraicGeometry
