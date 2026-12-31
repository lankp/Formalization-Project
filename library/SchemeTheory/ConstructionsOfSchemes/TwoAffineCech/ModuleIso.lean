/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/ModuleIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplexFunctor
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.TricomplexRotation
public import SchemeTheory.CohomologyOfSchemes.TwoAffineCech.Family

/-!
# The Čech complexes of isomorphic modules

A morphism of modules on a scheme over `Spec A` gives `A`-linear maps of alternating Čech cochains
that commute with the differentials. An isomorphism gives isomorphisms.

## Main definitions

* `DCAG.Cech.alternatingCechModuleObjLinearMap`: the maps given by a morphism.
* `DCAG.Cech.alternatingCechModuleObjCongr`: the isomorphisms given by an isomorphism.

## Main results

* `DCAG.TwoAffineCech.cechD_congr`: the isomorphisms commute with the Čech differential of a
  covering by two opens.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace DCAG.Cech

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) {I : Type u}
  (U : I → X.Opens) {F F' : X.Modules}

/-- The `A`-linear map of alternating Čech cochains given by a morphism of modules. -/
def alternatingCechModuleObjLinearMap (φ : F ⟶ F') (p : ℕ) :
    alternatingCechModuleObj f U F p →ₗ[A] alternatingCechModuleObj f U F' p :=
  letI := cochainModule f U F p
  letI := cochainModule f U F' p
  { toFun := fun s ↦ ⟨cochainMap U φ.mapPresheaf p s.1,
      cochainMap_isAlternating U φ.mapPresheaf p s.2⟩
    map_add' := fun s t ↦ Subtype.ext (map_add (cochainMap U φ.mapPresheaf p) s.1 t.1)
    map_smul' := fun a s ↦ Subtype.ext (by
      funext i
      change φ.app _ ((baseRingHom f (CechCochains.inter U i)).hom a • s.1 i) =
        (baseRingHom f (CechCochains.inter U i)).hom a • φ.app _ (s.1 i)
      exact Scheme.Modules.Hom.app_smul φ _ _) }

/-- The map given by a composite is the composite of the maps. -/
theorem alternatingCechModuleObjLinearMap_comp {F'' : X.Modules} (φ : F ⟶ F') (ψ : F' ⟶ F'')
    (p : ℕ) (s : alternatingCechModuleObj f U F p) :
    alternatingCechModuleObjLinearMap f U ψ p (alternatingCechModuleObjLinearMap f U φ p s) =
      alternatingCechModuleObjLinearMap f U (φ ≫ ψ) p s :=
  Subtype.ext (funext fun _ ↦ rfl)

/-- The map given by the identity is the identity. -/
theorem alternatingCechModuleObjLinearMap_id (p : ℕ) (s : alternatingCechModuleObj f U F p) :
    alternatingCechModuleObjLinearMap f U (𝟙 F) p s = s :=
  Subtype.ext (funext fun _ ↦ rfl)

/-- The `A`-linear isomorphism of alternating Čech cochains given by an isomorphism of modules. -/
def alternatingCechModuleObjCongr (e : F ≅ F') (p : ℕ) :
    alternatingCechModuleObj f U F p ≃ₗ[A] alternatingCechModuleObj f U F' p :=
  { alternatingCechModuleObjLinearMap f U e.hom p with
    invFun := alternatingCechModuleObjLinearMap f U e.inv p
    left_inv := fun s ↦ by
      change alternatingCechModuleObjLinearMap f U e.inv p
        (alternatingCechModuleObjLinearMap f U e.hom p s) = s
      rw [alternatingCechModuleObjLinearMap_comp, e.hom_inv_id,
        alternatingCechModuleObjLinearMap_id]
    right_inv := fun s ↦ by
      change alternatingCechModuleObjLinearMap f U e.hom p
        (alternatingCechModuleObjLinearMap f U e.inv p s) = s
      rw [alternatingCechModuleObjLinearMap_comp, e.inv_hom_id,
        alternatingCechModuleObjLinearMap_id] }

/-- The maps given by a morphism of modules commute with the Čech differentials. -/
theorem alternatingCechModuleObjLinearMap_d (φ : F ⟶ F') (p : ℕ)
    (s : alternatingCechModuleObj f U F p) :
    alternatingCechModuleObjLinearMap f U φ (p + 1) (alternatingCechModuleD f U F p s) =
      alternatingCechModuleD f U F' p (alternatingCechModuleObjLinearMap f U φ p s) :=
  Subtype.ext (cochainMap_cechD U φ.mapPresheaf p s.1)

end DCAG.Cech

namespace DCAG.TwoAffineCech

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (U : Cover.{u} → X.Opens) {F F' : X.Modules}

/-- The isomorphisms given by an isomorphism of modules commute with the Čech differential of a
covering by two opens. -/
theorem cechD_congr (e : F ≅ F') :
    (DCAG.Cech.alternatingCechModuleObjCongr f U e 1).toLinearMap ∘ₗ cechD f U F =
      cechD f U F' ∘ₗ (DCAG.Cech.alternatingCechModuleObjCongr f U e 0).toLinearMap := by
  ext s
  exact DCAG.Cech.alternatingCechModuleObjLinearMap_d f U e.hom 0 s

end DCAG.TwoAffineCech
