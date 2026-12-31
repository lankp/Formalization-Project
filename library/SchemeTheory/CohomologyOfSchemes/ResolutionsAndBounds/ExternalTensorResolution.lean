/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/ExternalTensorResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensorBiproduct
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.ExternalTensorAffinePiece
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.AffineGeneration
public import SchemeTheory.Schemes.ResolutionsAndBounds.ProductAffineCover

/-!
# Coherent modules on a product

Let `X` and `Y` be schemes of finite type over a Noetherian ring with the resolution property.
Every coherent module on the product is a quotient of `𝓔 ⊠ 𝓖` for finite locally free modules `𝓔`
on `X` and `𝓖` on `Y`.

## Main results

* `exists_isFiniteLocallyFree_epi_externalTensorProduct`: the statement for locally Noetherian
  schemes with Noetherian product.
* `exists_externalTensorProduct_epi`: the statement over a Noetherian ring.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0FZ0
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPowerColimit

universe u

noncomputable section

namespace AlgebraicGeometry

/-! ### Sections and epimorphisms -/

variable {Z : Scheme.{u}}

/-- The restrictions of sections compose. -/
theorem map_homOfLE_map_homOfLE (M : Z.Modules) {W₁ W₂ W₃ : Z.Opens}
    (h₁ : W₂ ≤ W₁) (h₂ : W₃ ≤ W₂) (x : Γ(M, W₁)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op x) =
      M.presheaf.map (homOfLE (h₂.trans h₁)).op x :=
  congr($(M.presheaf.map_comp (homOfLE h₁).op (homOfLE h₂).op) x).symm

/-- Homomorphisms of modules commute with the restriction of sections. -/
theorem app_map_homOfLE {M N : Z.Modules} (φ : M ⟶ N) {W W' : Z.Opens} (h : W' ≤ W)
    (x : Γ(M, W)) :
    φ.app W' (M.presheaf.map (homOfLE h).op x) = N.presheaf.map (homOfLE h).op (φ.app W x) :=
  PresheafOfModules.naturality_apply φ.val (homOfLE h).op x

/-- A homomorphism of modules is an epimorphism if every section of the target is locally in its
image. -/
theorem epi_of_exists_app_eq {M N : Z.Modules} (θ : M ⟶ N)
    (h : ∀ (W : Z.Opens) (t : Γ(N, W)) (p : Z), p ∈ W →
      ∃ (W' : Z.Opens) (hW : W' ≤ W), p ∈ W' ∧ ∃ x : Γ(M, W'),
        θ.app W' x = N.presheaf.map (homOfLE hW).op t) :
    Epi θ := by
  have hepi : @Epi (SheafOfModules Z.ringCatSheaf) _ _ _ θ :=
    DCAG.SheafOfModules.StalkEpiMono.epi_of_exists_sections _ fun W t p hp ↦ by
      obtain ⟨W', hW, hpW', x, hx⟩ := h W t p hp
      exact ⟨W', hW, hpW', x, hx⟩
  exact ⟨fun g₁ g₂ hg ↦ hepi.left_cancellation g₁ g₂ hg⟩

/-- Every section of the target of an epimorphism of modules is locally in its image. -/
theorem exists_app_eq_of_epi {M N : Z.Modules} (θ : M ⟶ N) (hθ : Epi θ)
    (W : Z.Opens) (t : Γ(N, W)) (p : Z) (hp : p ∈ W) :
    ∃ (W' : Z.Opens) (hW : W' ≤ W), p ∈ W' ∧ ∃ x : Γ(M, W'),
      θ.app W' x = N.presheaf.map (homOfLE hW).op t := by
  have hepi : @Epi (SheafOfModules Z.ringCatSheaf) _ _ _ θ :=
    ⟨fun g₁ g₂ hg ↦ hθ.left_cancellation g₁ g₂ hg⟩
  obtain ⟨W', hW, hpW', x, hx⟩ :=
    DCAG.SheafOfModules.StalkEpiMono.exists_sections_of_epi θ W t p hp
  exact ⟨W', hW, hpW', x, hx⟩

/-- Finitely many open neighbourhoods of a point contain a common one. -/
theorem exists_opens_mem_le_of_fin {T : Type u} [TopologicalSpace T] {p : T} :
    ∀ {k : ℕ} (W : Fin k → Opens T), (∀ j, p ∈ W j) → ∀ W₀ : Opens T, p ∈ W₀ →
      ∃ W' : Opens T, p ∈ W' ∧ W' ≤ W₀ ∧ ∀ j, W' ≤ W j := by
  intro k
  induction k with
  | zero => exact fun W _ W₀ hp₀ ↦ ⟨W₀, hp₀, le_rfl, fun j ↦ j.elim0⟩
  | succ k ih =>
    intro W hW W₀ hp₀
    obtain ⟨W', hpW', hle₀, hle⟩ := ih (fun j ↦ W j.succ) (fun j ↦ hW _) W₀ hp₀
    exact ⟨W' ⊓ W 0, ⟨hpW', hW 0⟩, inf_le_left.trans hle₀,
      Fin.cases inf_le_right fun j ↦ inf_le_left.trans (hle j)⟩

/-! ### Sections over a product of opens -/

variable {X Y S : Scheme.{u}}

/-- For a section `s` of `F` over `U ×_S V` there are finite locally free modules `𝓔` on `X` and `𝓖`
on `Y` and a homomorphism `𝓔 ⊠ 𝓖 ⟶ F` whose image contains, locally, every multiple of the
restrictions of `s`. -/
theorem exists_hom_app_eq_smul_restrict (f : X ⟶ S) (g : Y ⟶ S)
    [IsLocallyNoetherian X] [HasResolutionProperty X]
    [IsLocallyNoetherian Y] [HasResolutionProperty Y] [IsNoetherian (pullback f g)]
    (F : (pullback f g).Modules) [F.IsQuasicoherent] (U : X.Opens) (V : Y.Opens)
    (s : Γ(F, pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V)) :
    ∃ (E : X.Modules) (G : Y.Modules)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := Y.ringCatSheaf) G)
      (φ : externalTensorProduct f g E G ⟶ F),
      ∀ (W' : (pullback f g).Opens)
        (hW' : W' ≤ pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V)
        (c : Γ(pullback f g, W')) (p : (pullback f g : Scheme.{u})), p ∈ W' →
        ∃ (W'' : (pullback f g).Opens) (h : W'' ≤ W'), p ∈ W'' ∧
          ∃ u : Γ(externalTensorProduct f g E G, W''),
            φ.app W'' u =
              F.presheaf.map (homOfLE h).op (c • F.presheaf.map (homOfLE hW').op s) := by
  obtain ⟨n, E, G, hE, hG, ε, hε, ψ, w, hw⟩ :=
    exists_epi_externalTensorProduct_hom_app_eq_of_opens f g U V F s
  refine ⟨E, G, hE, hG, ε ≫ ψ, fun W' hW' c p hp ↦ ?_⟩
  obtain ⟨W'', h, hpW'', u, hu⟩ := exists_app_eq_of_epi ε hε W'
    (c • (idealPow (Scheme.IdealSheafData.externalProduct f g
      (Scheme.IdealSheafData.complementIdeal U)
      (Scheme.IdealSheafData.complementIdeal V)) n).presheaf.map (homOfLE hW').op w) p hp
  refine ⟨W'', h, hpW'', u, ?_⟩
  have h1 : (ε ≫ ψ).app W'' u = ψ.app W'' (ε.app W'' u) := rfl
  rw [h1, hu, app_map_homOfLE ψ h]
  refine congrArg (fun y ↦ (F.presheaf.map (homOfLE h).op) y) ?_
  rw [Scheme.Modules.Hom.app_smul, app_map_homOfLE ψ hW', hw]

/-! ### The resolution -/

/-- Let `X` and `Y` be locally Noetherian schemes with the resolution property and Noetherian
product over `S`.  Every coherent module on the product is a quotient of `𝓔 ⊠ 𝓖` for finite locally
free modules `𝓔` on `X` and `𝓖` on `Y`. -/
theorem exists_isFiniteLocallyFree_epi_externalTensorProduct (f : X ⟶ S) (g : Y ⟶ S)
    [IsLocallyNoetherian X] [HasResolutionProperty X]
    [IsLocallyNoetherian Y] [HasResolutionProperty Y] [IsNoetherian (pullback f g)]
    (F : (pullback f g).Modules) [F.IsCoherent] :
    ∃ (E : X.Modules) (G : Y.Modules)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := Y.ringCatSheaf) G)
      (q : externalTensorProduct f g E G ⟶ F), Epi q := by
  classical
  have : F.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isCoherent F
  obtain ⟨m, U, V, haff, hcov⟩ := exists_finite_affine_product_cover f g
  choose k s hs using fun i ↦ exists_fin_sections_generating_of_isCoherent F ⟨_, haff i⟩
  choose Em Gm hEm hGm φ hφ using fun (i : Fin m) (j : Fin (k i)) ↦
    exists_hom_app_eq_smul_restrict f g F (U i).1 (V i).1 (s i j)
  obtain ⟨E', G', hE', hG', θ, hfac⟩ := exists_factor_externalTensorProduct f g F
    (Λ := Σ i : Fin m, Fin (k i)) (fun l ↦ Em l.1 l.2) (fun l ↦ Gm l.1 l.2)
    (fun l ↦ hEm l.1 l.2) (fun l ↦ hGm l.1 l.2) (fun l ↦ φ l.1 l.2)
  choose ι hι using hfac
  refine ⟨E', G', hE', hG', θ, epi_of_exists_app_eq θ fun W t p hp ↦ ?_⟩
  obtain ⟨i, hpi⟩ := Opens.mem_iSup.mp (hcov.ge (Opens.mem_top p))
  obtain ⟨W₂, h₂, h₃, hpW₂, c, hc⟩ :=
    hs i inf_le_right
      (F.presheaf.map (homOfLE (inf_le_left :
        W ⊓ (pullback.fst f g ⁻¹ᵁ (U i).1 ⊓ pullback.snd f g ⁻¹ᵁ (V i).1) ≤ W)).op t)
      p ⟨hp, hpi⟩
  choose Wl hWl hpWl u hu using fun j ↦ hφ i j W₂ h₃ (c j) p hpW₂
  obtain ⟨Wc, hpWc, hWcW₂, hWcl⟩ := exists_opens_mem_le_of_fin Wl hpWl W₂ hpW₂
  let v : ∀ j, Γ(externalTensorProduct f g (Em i j) (Gm i j), Wc) := fun j ↦
    (externalTensorProduct f g (Em i j) (Gm i j)).presheaf.map (homOfLE (hWcl j)).op (u j)
  refine ⟨Wc, hWcW₂.trans (h₂.trans inf_le_left), hpWc, ∑ j, (ι ⟨i, j⟩).app Wc (v j), ?_⟩
  refine Eq.trans (map_sum (θ.app Wc).hom _ Finset.univ) ?_
  have hterm (j : Fin (k i)) : θ.app Wc ((ι ⟨i, j⟩).app Wc (v j)) =
      F.presheaf.map (homOfLE hWcW₂).op (c j • F.presheaf.map (homOfLE h₃).op (s i j)) := by
    have h4 : θ.app Wc ((ι ⟨i, j⟩).app Wc (v j)) = (φ i j).app Wc (v j) :=
      congrArg (fun χ ↦ Scheme.Modules.Hom.app χ Wc (v j)) (hι ⟨i, j⟩)
    rw [h4, app_map_homOfLE (φ i j) (hWcl j), hu j, map_homOfLE_map_homOfLE]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← map_sum (F.presheaf.map (homOfLE hWcW₂).op).hom,
    ← hc, map_homOfLE_map_homOfLE, map_homOfLE_map_homOfLE]

/-! ### Schemes over a Noetherian ring -/

/-- Let `X` and `Y` be schemes of finite type over a Noetherian ring with the resolution property.
Every coherent module on the product is a quotient of `𝓔 ⊠ 𝓖` for finite locally free modules `𝓔`
on `X` and `𝓖` on `Y`. -/
@[stacks 0FZ0]
theorem exists_externalTensorProduct_epi (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) (g : Y ⟶ Spec (.of R))
    [LocallyOfFiniteType f] [QuasiCompact f] [LocallyOfFiniteType g] [QuasiCompact g]
    [HasResolutionProperty X] [HasResolutionProperty Y]
    (F : (pullback f g).Modules) [F.IsCoherent] :
    ∃ (E : X.Modules) (G : Y.Modules)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E)
      (_ : SheafOfModules.IsFiniteLocallyFree (R := Y.ringCatSheaf) G)
      (q : externalTensorProduct f g E G ⟶ F), Epi q := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace (pullback f g : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst f g)
  have : IsLocallyNoetherian (pullback f g : Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f g)
  have : IsNoetherian (pullback f g) := ⟨⟩
  exact exists_isFiniteLocallyFree_epi_externalTensorProduct f g F

end AlgebraicGeometry

end
