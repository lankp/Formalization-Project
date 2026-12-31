/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.SectionRingGeometric.GlobalSections
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Stalk

/-!
# The nonvanishing locus of a product of sections

Let `L` be an invertible module on a scheme `X`, and let `s` and `t` be sections of `L ^⊗ n` and
`L ^⊗ m`.

## Main definitions

* `DCAG.SectionProduct.globalSection`: the global section given by a morphism from the monoidal
  unit.

## Main results

* `DCAG.SectionProduct.nonvanishingLocus_mul`, `DCAG.SectionProduct.nonvanishingOpen_mul`:
  `X_{st} = X_s ∩ X_t`.
* `DCAG.SectionProduct.of_mul_of`: the product of the section ring on homogeneous elements.
* `DCAG.SectionProduct.isInvertibleModule_natTensorPow`: the powers of an invertible module are
  invertible.

## Implementation notes

The additive and tensor instances on modules are local, since the ring structure of the section ring
is transported and its addition is not reducibly that of the direct sum. Rewriting with
`eq_triv_smul_res_basis` loops.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory Category AlgebraicGeometry Opposite MonoidalCategory
  DCAG.SheafOfModules.TensorSheafification
open CategoryTheory.MonoidalCategory (tensorPow)
open TopologicalSpace
open DCAG.ModuleStalk DCAG.Ample

universe u

namespace DCAG.SectionProduct

variable {X : Scheme.{u}}

/-- An invertible module has a trivialization on a neighbourhood of every point. -/
theorem exists_trivialization_at (M : X.Modules) [IsInvertibleModule X M] (x : X) :
    ∃ (V : X.Opens) (_ : x ∈ V),
      Nonempty (DCAG.SheafDescent.Trivialization X.presheaf M.val V) := by
  obtain ⟨V, hV, htriv⟩ := DCAG.SheafRankOne.exists_cover_trivialization_of_isInvertible
    (X := X.toRingedSpace) X.ringCatSheaf.2 M
  obtain ⟨z, hz⟩ : ∃ z : X, x ∈ V z := Opens.mem_iSup.mp (hV ▸ Opens.mem_top x)
  exact ⟨V z, hz, htriv z⟩

/-- The stalk `M_x` of an invertible module is not `𝔪_x · M_x`. -/
theorem exists_notMem_maximalSmul (M : X.Modules) [IsInvertibleModule X M] (x : X) :
    ∃ z : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x, z ∉ maximalSmul M x := by
  obtain ⟨V, hxV, ⟨t⟩⟩ := exists_trivialization_at M x
  exact ⟨_, DCAG.NonvanishingOpen.notMem_maximalSmul_germ_basis t hxV⟩

variable {M : X.Modules} {V : X.Opens}
  (t : DCAG.SheafDescent.Trivialization X.presheaf M.val V)

/-- Over an open inside a trivializing open, a section is its trivializing function times the
restriction of the basis section. -/
theorem eq_triv_smul_res_basis {W : X.Opens} (h : W ⟶ V) (u : Γ(M, W)) :
    u = DCAG.NonvanishingOpen.triv t h u •
      M.presheaf.map h.op (DCAG.NonvanishingOpen.basis t) := by
  refine (t.θ W h).injective ?_
  change DCAG.NonvanishingOpen.triv t h u = DCAG.NonvanishingOpen.triv t h _
  rw [DCAG.NonvanishingOpen.triv_smul, DCAG.NonvanishingOpen.triv_res_basis, mul_one]

/-- The germ of the basis section of a trivialization generates the stalk. -/
theorem exists_smul_germ_basis {x : X} (hx : x ∈ V)
    (z : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    ∃ r : X.presheaf.stalk x,
      z = r • (M.presheaf.germ V x hx).hom (DCAG.NonvanishingOpen.basis t) := by
  obtain ⟨W, hWV, hxW, u, hu⟩ := TopCat.Presheaf.exists_le_germ_eq M.presheaf z hx
  refine ⟨(X.presheaf.germ W x hxW).hom
    (DCAG.NonvanishingOpen.triv t (homOfLE hWV) u), ?_⟩
  have h1 : z = (M.presheaf.germ W x hxW).hom
      (DCAG.NonvanishingOpen.triv t (homOfLE hWV) u •
        M.presheaf.map (homOfLE hWV).op (DCAG.NonvanishingOpen.basis t)) := by
    rw [← eq_triv_smul_res_basis t (homOfLE hWV) u]
    exact hu.symm
  rw [h1, germ_smul, TopCat.Presheaf.germ_res_apply]

/-- The germ of a global section is that of its trivializing function times the germ of the basis
section. -/
theorem Γgerm_eq_smul_germ_basis (s : Γ(M, ⊤)) {x : X} (hx : x ∈ V) :
    (M.presheaf.Γgerm x).hom s =
      (X.presheaf.germ V x hx).hom (DCAG.NonvanishingOpen.trivTop t s) •
        (M.presheaf.germ V x hx).hom (DCAG.NonvanishingOpen.basis t) := by
  have hsV : M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s =
      DCAG.NonvanishingOpen.trivTop t s • DCAG.NonvanishingOpen.basis t :=
    DCAG.NonvanishingOpen.eq_triv_smul_basis t _
  rw [← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : V ≤ ⊤)) M.presheaf x hx s,
    hsV, germ_smul]

/-- The germ at `x` of a global section of an invertible module that does not vanish at `x`
generates the stalk. -/
theorem exists_smul_Γgerm (M : X.Modules) [IsInvertibleModule X M] (s : Γ(M, ⊤)) {x : X}
    (hx : x ∈ nonvanishingLocus M s)
    (z : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    ∃ r : X.presheaf.stalk x, z = r • (M.presheaf.Γgerm x).hom s := by
  obtain ⟨V, hxV, ⟨t⟩⟩ := exists_trivialization_at M x
  obtain ⟨a, ha⟩ := (DCAG.NonvanishingOpen.mem_nonvanishingLocus_iff_isUnit t s hxV).mp hx
  obtain ⟨r, hr⟩ := exists_smul_germ_basis t hxV z
  refine ⟨r * ↑a⁻¹, ?_⟩
  rw [Γgerm_eq_smul_germ_basis t s hxV, ← ha, smul_smul, mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, mul_one]
  exact hr

/-- A generator of the stalk `M_x` of an invertible module does not lie in `𝔪_x · M_x`. -/
theorem notMem_maximalSmul_of_generates (M : X.Modules) [IsInvertibleModule X M] (x : X)
    {z : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x}
    (hz : ∀ w, ∃ r : X.presheaf.stalk x, w = r • z) : z ∉ maximalSmul M x := by
  intro hmem
  obtain ⟨w, hw⟩ := exists_notMem_maximalSmul M x
  obtain ⟨r, hr⟩ := hz w
  exact hw (hr ▸ Submodule.smul_mem _ r hmem)

/-- The map on stalks of a morphism `M ⟶ N` sends `𝔪_x · M_x` to `𝔪_x · N_x`. -/
theorem mapFun_mem_maximalSmul {M N : X.Modules} (φ : M ⟶ N) (x : X)
    {z : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x} (hz : z ∈ maximalSmul M x) :
    mapFun φ x z ∈ maximalSmul N x := by
  have hle : Submodule.map (DCAG.ModuleStalk.map φ x) (maximalSmul M x) ≤ maximalSmul N x := by
    rw [maximalSmul, maximalSmul, Submodule.map_smul'']
    exact smul_mono_right _ le_top
  exact hle (Submodule.mem_map_of_mem hz)

section Unit

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-- The global section of `F` given by a morphism from the monoidal unit to `F`. -/
noncomputable def globalSection (X : Scheme.{u}) (F : X.Modules) (f : 𝟙_ X.Modules ⟶ F) :
    Γ(F, ⊤) :=
  DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv X F f

/-- The global section of `f ≫ g` is the image under `g` of that of `f`. -/
theorem globalSection_comp (F G : X.Modules) (f : 𝟙_ X.Modules ⟶ F) (g : F ⟶ G) :
    globalSection X G (f ≫ g) = g.app ⊤ (globalSection X F f) := rfl

/-- The germ of the global section of `f ≫ g` is the image under `g` of that of `f`. -/
theorem Γgerm_globalSection_comp (F G : X.Modules) (f : 𝟙_ X.Modules ⟶ F) (g : F ⟶ G) (x : X) :
    (G.presheaf.Γgerm x).hom (globalSection X G (f ≫ g)) =
      mapFun g x ((F.presheaf.Γgerm x).hom (globalSection X F f)) := by
  rw [globalSection_comp, mapFun_Γgerm]

/-- A morphism from the monoidal unit to an invertible module is surjective on the stalk at `x` if
its global section does not vanish at `x`. -/
theorem surjStalk_of_mem_nonvanishingLocus (F : X.Modules) [IsInvertibleModule X F]
    (f : 𝟙_ X.Modules ⟶ F) (x : X)
    (hx : x ∈ nonvanishingLocus F (globalSection X F f)) : SurjStalk f x := by
  have key : mapFun f x (((𝟙_ X.Modules).presheaf.Γgerm x).hom
        (globalSection X (𝟙_ X.Modules) (𝟙 (𝟙_ X.Modules)))) =
      (F.presheaf.Γgerm x).hom (globalSection X F f) := by
    rw [← Γgerm_globalSection_comp, Category.id_comp]
  intro z
  obtain ⟨r, hr⟩ := exists_smul_Γgerm F (globalSection X F f) hx z
  exact ⟨r • _, by rw [mapFun_smul, key, hr]⟩

section Mul

/-- The germ of a product `s * t` is the image of the germ of `t` under multiplication by `s`. -/
theorem Γgerm_globalSection_mul (L : X.Modules) (n m : ℕ)
    (s : DCAG.GradedSections.powSections L n)
    (t : DCAG.GradedSections.powSections L m) (x : X) :
    ((tensorPow L (n + m)).presheaf.Γgerm x).hom
        (globalSection X _ (DCAG.GradedSections.mul s t)) =
      mapFun (DCAG.GradedSections.mulMap s m) x
        (((tensorPow L m).presheaf.Γgerm x).hom (globalSection X _ t)) :=
  Γgerm_globalSection_comp (tensorPow L m)
    (tensorPow L (n + m)) t (DCAG.GradedSections.mulMap s m) x

/-- The global section of a product `s * t` is the image of that of `t` under multiplication by
`s`. -/
theorem globalSection_mul (L : X.Modules) (n m : ℕ) (s : DCAG.GradedSections.powSections L n)
    (t : DCAG.GradedSections.powSections L m) :
    globalSection X _ (DCAG.GradedSections.mul s t) =
      (DCAG.GradedSections.mulMap s m).app ⊤ (globalSection X _ t) := rfl

/-- The product `s * t` vanishes where `t` does. -/
theorem nonvanishingLocus_mul_subset_right (L : X.Modules) (n m : ℕ)
    (s : DCAG.GradedSections.powSections L n)
    (t : DCAG.GradedSections.powSections L m) :
    nonvanishingLocus (tensorPow L (n + m))
        (globalSection X _ (DCAG.GradedSections.mul s t)) ⊆
      nonvanishingLocus (tensorPow L m) (globalSection X _ t) := by
  intro x hx
  rw [mem_nonvanishingLocus_iff] at hx ⊢
  intro hc
  exact hx ((Γgerm_globalSection_mul L n m s t x).symm ▸
    mapFun_mem_maximalSmul (DCAG.GradedSections.mulMap s m) x hc)

variable (L : X.Modules) [IsInvertibleModule X L]

/-- The powers of an invertible module are invertible. -/
instance isInvertibleModule_natTensorPow (n : ℕ) :
    IsInvertibleModule X (tensorPow L n) :=
  isInvertibleModule_tensorPowModule X L (n : ℤ)

/-- The products `s * t` and `t * s` have the same nonvanishing locus. -/
theorem nonvanishingLocus_mul_comm (n m : ℕ) (s : DCAG.GradedSections.powSections L n)
    (t : DCAG.GradedSections.powSections L m) :
    nonvanishingLocus (tensorPow L (m + n))
        (globalSection X _ (DCAG.GradedSections.mul t s)) =
      nonvanishingLocus (tensorPow L (n + m))
        (globalSection X _ (DCAG.GradedSections.mul s t)) := by
  have he : DCAG.GradedSections.mul t s =
      DCAG.GradedSections.mul s t ≫
        DCAG.GradedSections.powCongr L (Nat.add_comm n m) :=
    (DCAG.GradedSections.mul_comm' s t).symm
  rw [he, globalSection_comp]
  exact nonvanishingLocus_congr
    (eqToIso (congrArg (tensorPow L) (Nat.add_comm n m))) _

/-- The nonvanishing locus of a product of two sections of powers of an invertible module is the
intersection of those of the factors. -/
theorem nonvanishingLocus_mul (n m : ℕ) (s : DCAG.GradedSections.powSections L n)
    (t : DCAG.GradedSections.powSections L m) :
    nonvanishingLocus (tensorPow L (n + m))
        (globalSection X _ (DCAG.GradedSections.mul s t)) =
      nonvanishingLocus (tensorPow L n) (globalSection X _ s) ∩
        nonvanishingLocus (tensorPow L m) (globalSection X _ t) := by
  refine Set.Subset.antisymm (Set.subset_inter ?_ (nonvanishingLocus_mul_subset_right L n m s t))
    ?_
  · rw [← nonvanishingLocus_mul_comm L n m s t]
    exact nonvanishingLocus_mul_subset_right L m n t s
  · rintro x ⟨hs, ht⟩
    rw [mem_nonvanishingLocus_iff]
    refine notMem_maximalSmul_of_generates _ x fun w ↦ ?_
    obtain ⟨v, hv⟩ := surjStalk_mulMap L n s x
      (surjStalk_of_mem_nonvanishingLocus _ s x hs) m w
    obtain ⟨r, hrv⟩ := exists_smul_Γgerm (tensorPow L m)
      (globalSection X _ t) ht v
    exact ⟨r, by rw [← hv, hrv, mapFun_smul, Γgerm_globalSection_mul]⟩

/-- The nonvanishing open of a product of two sections of powers of an invertible module is the
intersection of those of the factors. -/
theorem nonvanishingOpen_mul (n m : ℕ) (s : DCAG.GradedSections.powSections L n)
    (t : DCAG.GradedSections.powSections L m) :
    DCAG.NonvanishingOpen.nonvanishingOpen X (tensorPow L (n + m))
        (globalSection X _ (DCAG.GradedSections.mul s t)) =
      DCAG.NonvanishingOpen.nonvanishingOpen X (tensorPow L n)
          (globalSection X _ s) ⊓
        DCAG.NonvanishingOpen.nonvanishingOpen X (tensorPow L m)
          (globalSection X _ t) :=
  Opens.ext (nonvanishingLocus_mul L n m s t)

end Mul

section Carrier

variable (L : X.Modules)

attribute [local instance] DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive
  DCAG.SectionRingGeometric.schemeSectionCommRing

/-- The product of two homogeneous elements of the section ring. -/
theorem of_mul_of (n m : ℕ) (s : DCAG.GradedSections.powSections L n)
    (t : DCAG.GradedSections.powSections L m) :
    DirectSum.of (DCAG.GradedSections.powSections L) n s *
        DirectSum.of (DCAG.GradedSections.powSections L) m t =
      DirectSum.of (DCAG.GradedSections.powSections L) (n + m)
        (DCAG.GradedSections.mul s t) :=
  DirectSum.of_mul_of s t

end Carrier

end Unit

end DCAG.SectionProduct
