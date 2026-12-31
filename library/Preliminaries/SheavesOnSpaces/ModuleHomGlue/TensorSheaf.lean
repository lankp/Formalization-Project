/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleHomGlue/TensorSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafUnitSections
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Restrict

/-!
# Local morphisms from a tensor product of sheaves of modules

## Main results

* `DCAG.AlgebraicGeometry.ModuleHomGlue.localApp_eq_of_toTensorSheafSection`: morphisms from the
  restrictions of a tensor product `F ⊗ G` to two open subschemes agree on the sections over a
  common open subset if they agree on the images of the tensors `a ⊗ b`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open scoped TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.ModuleHomGlue

open DCAG.SheafOfModules.TensorStalkRingedSpace

/-- If the restriction of `s` to `B` is a sum of sections, then the restriction of the image of `s`
is the sum of their images. -/
private theorem restrict_localApp_eq_sum {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (ψ : M.restrict f ⟶ N.restrict f) {V B : Y.Opens} (hV : V ≤ f ''ᵁ ⊤)
    (hB : B ≤ V) {s : Γ(M, V)} {n : ℕ} {m : Fin n → Γ(M, B)}
    (hs : M.presheaf.map (homOfLE hB).op s = ∑ j, m j) :
    N.presheaf.map (homOfLE hB).op (localApp f ψ (image_preimage_eq_self f hV) s) =
      ∑ j, localApp f ψ (image_preimage_eq_self f (hB.trans hV)) (m j) := by
  rw [← localApp_map f ψ (image_preimage_eq_self f hV) (image_preimage_eq_self f (hB.trans hV)) hB,
    hs]
  exact map_sum (ConcreteCategory.hom (localApp f ψ (image_preimage_eq_self f (hB.trans hV)))) _ _

/-- Let `f : Z₁ ⟶ X` and `g : Z₂ ⟶ X` be open immersions. Morphisms from the restrictions of `F ⊗ G`
to `Z₁` and `Z₂` agree on the sections over an open subset of both images if they agree on the
images of `a ⊗ b` for all local sections `a` of `F` and `b` of `G`. -/
theorem localApp_eq_of_toTensorSheafSection {X Z₁ Z₂ : Scheme.{u}}
    (f : Z₁ ⟶ X) (g : Z₂ ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g]
    {F G N : X.Modules}
    (ψ : Scheme.Modules.restrict ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))) f ⟶
      N.restrict f)
    (ψ' : Scheme.Modules.restrict ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))) g ⟶
      N.restrict g)
    {V : X.Opens} {W₁ : Z₁.Opens} {W₂ : Z₂.Opens}
    (h₁ : f ''ᵁ W₁ = V) (h₂ : g ''ᵁ W₂ = V)
    (hpt : ∀ (V₀ : X.Opens) (p₁ : f ''ᵁ (f ⁻¹ᵁ V₀) = V₀) (p₂ : g ''ᵁ (g ⁻¹ᵁ V₀) = V₀)
      (a : ToType (F.val.obj (op V₀))) (b : ToType (G.val.obj (op V₀))),
      localApp f ψ p₁ (toTensorSheafSection X.toRingedSpace F G (op V₀) (a ⊗ₜ b))
        = localApp g ψ' p₂ (toTensorSheafSection X.toRingedSpace F G (op V₀) (a ⊗ₜ b))) :
    localApp f ψ h₁ = localApp g ψ' h₂ := by
  have hVf : V ≤ f ''ᵁ (⊤ : Z₁.Opens) := h₁ ▸ Scheme.Hom.image_mono f le_top
  have hVg : V ≤ g ''ᵁ (⊤ : Z₂.Opens) := h₂ ▸ Scheme.Hom.image_mono g le_top
  rw [localApp_congr f ψ h₁ (image_preimage_eq_self f hVf),
    localApp_congr g ψ' h₂ (image_preimage_eq_self g hVg)]
  refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  obtain ⟨S, hS, hsum⟩ := DCAG.SheafOfModules.TensorUnit.exists_sieve_sum_toTensorSheafSection
    X.toRingedSpace F G V t
  choose B kB hkB hxB using fun x : V ↦ hS x.1 x.2
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf N.isSheaf
    (fun x : V ↦ B x) (fun x ↦ (kB x).le) (fun y hy ↦ ?_) fun x ↦ ?_
  · exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxB ⟨y, hy⟩⟩
  obtain ⟨n, a, b, hab⟩ := hsum (kB x) (hkB x)
  have hBV : B x ≤ V := (kB x).le
  refine (restrict_localApp_eq_sum f ψ hVf hBV hab).trans (Eq.trans ?_
    (restrict_localApp_eq_sum g ψ' hVg hBV hab).symm)
  exact Finset.sum_congr rfl fun j _ ↦ hpt (B x) _ _ (a j) (b j)

end DCAG.AlgebraicGeometry.ModuleHomGlue
