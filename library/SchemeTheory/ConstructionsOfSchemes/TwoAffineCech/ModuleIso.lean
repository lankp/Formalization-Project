/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/ModuleIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplexFunctor
public import SchemeTheory.CohomologyOfSchemes.TwoAffineCech.Family

/-!
# The two-term Čech complex of isomorphic modules

An isomorphism `e : F ≅ F'` of `𝒪_X`-modules on a scheme over `Spec A` induces `A`-linear
equivalences of the alternating Čech complexes, compatible with the differentials.

## Main definitions

* `DCAG.Cech.alternatingCechModuleObjCongr`: the degreewise equivalence.

## Main results

* `DCAG.TwoAffineCech.cechD_congr`: the two-term Čech differential is invariant under
  isomorphism of the module.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace DCAG.Cech

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) {I : Type u}
  (U : I → X.Opens) {F F' : X.Modules}

/-- A morphism of modules acts `A`-linearly on alternating Čech cochains. -/
def alternatingCechModuleObjLinearMap (φ : F ⟶ F') (p : ℕ) :
    alternatingCechModuleObj f U F p →ₗ[A] alternatingCechModuleObj f U F' p :=
  letI := cochainModule f U F p
  letI := cochainModule f U F' p
  { toFun := fun s => ⟨cochainMap U φ.mapPresheaf p s.1,
      cochainMap_isAlternating U φ.mapPresheaf p s.2⟩
    map_add' := fun s t => Subtype.ext (map_add (cochainMap U φ.mapPresheaf p) s.1 t.1)
    map_smul' := fun a s => Subtype.ext (by
      funext i
      change φ.app _ ((baseRingHom f (CechCochains.inter U i)).hom a • s.1 i) =
        (baseRingHom f (CechCochains.inter U i)).hom a • φ.app _ (s.1 i)
      exact Scheme.Modules.Hom.app_smul φ _ _) }

/-- The action of `φ ≫ ψ` on alternating Čech cochains is the action of `φ` followed by that of
`ψ`. -/
theorem alternatingCechModuleObjLinearMap_comp {F'' : X.Modules} (φ : F ⟶ F') (ψ : F' ⟶ F'')
    (p : ℕ) (s : alternatingCechModuleObj f U F p) :
    alternatingCechModuleObjLinearMap f U ψ p (alternatingCechModuleObjLinearMap f U φ p s) =
      alternatingCechModuleObjLinearMap f U (φ ≫ ψ) p s :=
  Subtype.ext (funext fun _ => rfl)

/-- The identity morphism of a module acts as the identity on alternating Čech cochains. -/
theorem alternatingCechModuleObjLinearMap_id (p : ℕ) (s : alternatingCechModuleObj f U F p) :
    alternatingCechModuleObjLinearMap f U (𝟙 F) p s = s :=
  Subtype.ext (funext fun _ => rfl)

/-- **An isomorphism of modules induces an `A`-linear equivalence of alternating Čech
cochains.** -/
def alternatingCechModuleObjCongr (e : F ≅ F') (p : ℕ) :
    alternatingCechModuleObj f U F p ≃ₗ[A] alternatingCechModuleObj f U F' p :=
  { alternatingCechModuleObjLinearMap f U e.hom p with
    invFun := alternatingCechModuleObjLinearMap f U e.inv p
    left_inv := fun s => by
      change alternatingCechModuleObjLinearMap f U e.inv p
        (alternatingCechModuleObjLinearMap f U e.hom p s) = s
      rw [alternatingCechModuleObjLinearMap_comp, e.hom_inv_id,
        alternatingCechModuleObjLinearMap_id]
    right_inv := fun s => by
      change alternatingCechModuleObjLinearMap f U e.hom p
        (alternatingCechModuleObjLinearMap f U e.inv p s) = s
      rw [alternatingCechModuleObjLinearMap_comp, e.inv_hom_id,
        alternatingCechModuleObjLinearMap_id] }

/-- The action of a morphism of modules commutes with the alternating Čech differential. -/
theorem alternatingCechModuleObjLinearMap_d (φ : F ⟶ F') (p : ℕ)
    (s : alternatingCechModuleObj f U F p) :
    alternatingCechModuleObjLinearMap f U φ (p + 1) (alternatingCechModuleD f U F p s) =
      alternatingCechModuleD f U F' p (alternatingCechModuleObjLinearMap f U φ p s) :=
  Subtype.ext (cochainMap_cechD U φ.mapPresheaf p s.1)

end DCAG.Cech

namespace DCAG.TwoAffineCech

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (U : Cover.{u} → X.Opens) {F F' : X.Modules}

/-- **The two-term Čech differential is invariant under isomorphism of the module.** -/
theorem cechD_congr (e : F ≅ F') :
    (DCAG.Cech.alternatingCechModuleObjCongr f U e 1).toLinearMap ∘ₗ cechD f U F =
      cechD f U F' ∘ₗ (DCAG.Cech.alternatingCechModuleObjCongr f U e 0).toLinearMap := by
  ext s
  exact DCAG.Cech.alternatingCechModuleObjLinearMap_d f U e.hom 0 s

end DCAG.TwoAffineCech
