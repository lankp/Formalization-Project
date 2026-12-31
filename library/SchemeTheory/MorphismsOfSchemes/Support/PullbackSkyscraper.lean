/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/PullbackSkyscraper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSupport
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Preliminaries.Tags.StacksAttribute

/-!
# The support of a pullback

## Main definitions

* `DCAG.Modules.schemeSkyscraper`: the skyscraper module at a point `z` with value an
  `𝒪_{X,z}`-module.
* `DCAG.Modules.pushforwardSkyscraperIso`: the direct image of a skyscraper is a skyscraper.

## Main results

* `DCAG.Modules.supp_pullback`: for a module `ℱ` of finite type, `Supp f^* ℱ = f⁻¹ Supp ℱ`.

## References

* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Limits AlgebraicGeometry

universe u

namespace DCAG.Modules

variable {X Y : Scheme.{u}}

/-- The skyscraper module at a point `z` of a scheme `X` with value an `𝒪_{X,z}`-module. -/
noncomputable def schemeSkyscraper (z : X) (V : ModuleCat.{u} ↑(X.presheaf.stalk z)) :
    X.Modules :=
  skyscraper X.sheaf z V

/-- The direct image along `f` of the skyscraper at `y` with value `V` is the skyscraper at `f y`
with value `V` as an `𝒪_{X,f y}`-module. -/
noncomputable def pushforwardSkyscraperIso (f : Y ⟶ X) (y : Y)
    (V : ModuleCat.{u} ↑(Y.presheaf.stalk y)) :
    (Scheme.Modules.pushforward f).obj (schemeSkyscraper y V) ≅
      schemeSkyscraper (f y) ((ModuleCat.restrictScalars (f.stalkMap y).hom).obj V) where
  hom := ⟨PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun g : PLift (y ∈ f ⁻¹ᵁ U.unop) → ↑V ↦ fun h ↦ g ⟨h.down⟩)
          (fun _ _ ↦ rfl))
      naturality := by intros; rfl }
    (fun U r m ↦ funext fun h ↦
      congrArg (fun a ↦ a • m ⟨h.down⟩)
        (f.germ_stalkMap_apply U.unop y h.down r).symm)⟩
  inv := ⟨PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun g : PLift (f y ∈ U.unop) → ↑V ↦ fun h ↦ g ⟨h.down⟩)
          (fun _ _ ↦ rfl))
      naturality := by intros; rfl }
    (fun U r m ↦ funext fun h ↦
      congrArg (fun a ↦ a • m ⟨h.down⟩)
        (f.germ_stalkMap_apply U.unop y h.down r))⟩
  hom_inv_id := Scheme.Modules.hom_ext _ _ fun _ ↦ rfl
  inv_hom_id := Scheme.Modules.hom_ext _ _ fun _ ↦ rfl

/-- For a local homomorphism `g : R ⟶ S`, the map of residue fields as an `R`-linear map. -/
noncomputable def residueFieldMapRestrict {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (g : R →+* S) [IsLocalHom g] :
    IsLocalRing.ResidueField R →ₗ[R]
      ↑((ModuleCat.restrictScalars g).obj (ModuleCat.of S (IsLocalRing.ResidueField S))) where
  toFun := IsLocalRing.ResidueField.map g
  map_add' := map_add _
  map_smul' a c := by
    change IsLocalRing.ResidueField.map g (a • c) = _
    rw [Algebra.smul_def,
      show algebraMap R (IsLocalRing.ResidueField R) a = IsLocalRing.residue R a from rfl,
      map_mul, IsLocalRing.ResidueField.map_residue]
    exact (Algebra.smul_def (g a) _).symm

/-- Let `g : A ⟶ B` be a local homomorphism, `M` a finite `A`-module and `P` a `B`-module with
`Hom_B(P, V) ≃ Hom_A(M, V)` for all `V`. Then `P` is nonzero if and only if `M` is. -/
private theorem nontrivial_iff_of_homEquiv {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (g : A →+* B) [IsLocalHom g] {M P : Type u} [AddCommGroup M]
    [Module A M] [Module.Finite A M] [AddCommGroup P] [Module B P]
    (e : ∀ V : ModuleCat.{u} B, (P →ₗ[B] V) ≃ (M →ₗ[A] (ModuleCat.restrictScalars g).obj V)) :
    Nontrivial P ↔ Nontrivial M := by
  refine ⟨fun hP ↦ ?_, fun hM ↦ ?_⟩
  · by_contra hc
    have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hc
    have : Subsingleton (P →ₗ[B] P) := (e (ModuleCat.of B P)).injective.subsingleton
    exact one_ne_zero (α := Module.End B P) (Subsingleton.elim _ _)
  · by_contra hc
    have : Subsingleton P := not_nontrivial_iff_subsingleton.mp hc
    obtain ⟨φ, hφ⟩ := DCAG.Support.exists_surjective_toResidueField (R := A) (M := M)
    obtain ⟨m, hm⟩ := hφ 1
    have := (e (ModuleCat.of B (IsLocalRing.ResidueField B))).symm.injective.subsingleton
    have h0 : IsLocalRing.ResidueField.map g (φ m) = 0 := LinearMap.congr_fun
      (Subsingleton.elim ((residueFieldMapRestrict g).comp φ) 0) m
    rw [hm, map_one] at h0
    exact one_ne_zero h0

/-- For a morphism `f : Y ⟶ X` and an `𝒪_X`-module `ℱ` of finite type, `Supp f^* ℱ = f⁻¹ Supp ℱ`
([Stacks, Tag 056J]). -/
theorem supp_pullback (f : Y ⟶ X) (F : X.Modules) [F.IsFiniteType] :
    SheafOfModules.supp ((Scheme.Modules.pullback f).obj F) =
      f ⁻¹' SheafOfModules.supp F := by
  ext y
  simp only [Set.mem_preimage]
  refine Iff.trans
    (SheafOfModules.mem_supp_iff_nontrivial_stalk ((Scheme.Modules.pullback f).obj F) y)
    (Iff.trans ?_ (SheafOfModules.mem_supp_iff_nontrivial_stalk F (f y)).symm)
  change Nontrivial ↑(TopCat.Presheaf.stalk ((Scheme.Modules.pullback f).obj F).val.presheaf y) ↔
    Nontrivial ↑(TopCat.Presheaf.stalk F.val.presheaf (f y))
  let : Module ↑(X.presheaf.stalk (f y)) ↑(TopCat.Presheaf.stalk F.val.presheaf (f y)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier F.val (f y)
  let : Module ↑(Y.presheaf.stalk y)
      ↑(TopCat.Presheaf.stalk ((Scheme.Modules.pullback f).obj F).val.presheaf y) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      ((Scheme.Modules.pullback f).obj F).val y
  have key : ∀ V : ModuleCat.{u} ↑(Y.presheaf.stalk y),
      (↑(TopCat.Presheaf.stalk ((Scheme.Modules.pullback f).obj F).val.presheaf y) →ₗ[
          ↑(Y.presheaf.stalk y)] ↑V) ≃
        (↑(TopCat.Presheaf.stalk F.val.presheaf (f y)) →ₗ[↑(X.presheaf.stalk (f y))]
          ↑((ModuleCat.restrictScalars (f.stalkMap y).hom).obj V)) := fun V ↦
    (skyscraperHomEquiv Y.sheaf y V ((Scheme.Modules.pullback f).obj F)).symm.trans
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv F (schemeSkyscraper y V)).trans
        (((Iso.refl F).homCongr (pushforwardSkyscraperIso f y V)).trans
          (skyscraperHomEquiv X.sheaf (f y) _ F)))
  have : Module.Finite ↑(X.presheaf.stalk (f y)) ↑(TopCat.Presheaf.stalk F.val.presheaf (f y)) :=
    SheafOfModules.finite_stalk X.sheaf F (f y)
  exact nontrivial_iff_of_homEquiv (f.stalkMap y).hom key

end DCAG.Modules
