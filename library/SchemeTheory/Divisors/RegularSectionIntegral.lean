/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.Schemes.TorsionQuasicoherent.Local
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.Divisors.ZeroSchemeRegular

/-!
# Sections of invertible modules on integral schemes

Let `L` be an invertible module on an integral scheme `X`. A nonzero global section of `L` is
regular, and its zero scheme is an effective Cartier divisor. A global section that vanishes on a
nonempty open is zero.

## Main results

* `AlgebraicGeometry.eq_zero_of_map_le_top_eq_zero_of_isIntegral`
* `AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero`
* `AlgebraicGeometry.isEffectiveCartierDivisor_zeroScheme_of_ne_zero`

## References

* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 0AXR](https://stacks.math.columbia.edu/tag/0AXR)
* [Stacks Project, Tag 0B40](https://stacks.math.columbia.edu/tag/0B40)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.TorsionQuasicoherent

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] (L : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

include L in
/-- A section of `L` over an affine open on which `L` is trivial is zero if its germ at the generic
point is. -/
private theorem eq_zero_of_germ_genericPoint_eq_zero (U : X.affineOpens) [Nonempty U.1]
    (e : Γ(L, U.1) ≃ₗ[Γ(X, U.1)] Γ(X, U.1)) {s : Γ(L, U.1)}
    (hs : L.presheaf.germ U.1 (genericPoint X) (genericPoint_mem U.1) s = 0) :
    s = 0 := by
  have := isQuasicoherent_of_isInvertible L
  obtain ⟨b, hb, hbs⟩ := exists_ne_zero_smul_eq_zero L U.2 hs
  have : IsDomain Γ(X, U.1) := IsIntegral.component_integral U.1
  have hba : b * e s = 0 := by rw [← smul_eq_mul, ← map_smul, hbs, map_zero]
  have hes : e s = 0 := (mul_eq_zero.mp hba).resolve_left hb
  simpa using e.injective (by simpa using hes)

include L in
/-- A global section of an invertible module on an integral scheme is zero if it vanishes on a
nonempty open. -/
theorem eq_zero_of_map_le_top_eq_zero_of_isIntegral (s : Γ(L, ⊤)) {U : X.Opens} [Nonempty U]
    (hU : L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = 0) : s = 0 := by
  have hUne : (U : Set X).Nonempty := Set.nonempty_coe_sort.mp ‹Nonempty U›
  apply TopCat.Presheaf.section_ext
    (⟨L.val.presheaf, L.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat)
    ⊤ s 0
  intro x hx
  obtain ⟨V, hxV, -, ⟨e⟩⟩ := exists_affineOpens_linearEquiv_le X L x ⊤ hx
  have hVn : Nonempty (V.1 : X.Opens) := ⟨⟨x, hxV⟩⟩
  have hVne : (V.1 : Set X).Nonempty := ⟨x, hxV⟩
  obtain ⟨y, hy⟩ := nonempty_preirreducible_inter V.1.isOpen U.isOpen hVne hUne
  have hWn : Nonempty (V.1 ⊓ U : X.Opens) := ⟨⟨y, hy⟩⟩
  have hWV : (V.1 ⊓ U : X.Opens) ≤ V.1 := inf_le_left
  have hWU : (V.1 ⊓ U : X.Opens) ≤ U := inf_le_right
  have hW : L.presheaf.map (homOfLE (le_top : (V.1 ⊓ U : X.Opens) ≤ ⊤)).op s = 0 := by
    rw [← Scheme.Modules.map_map_le_top L s hWU, hU, map_zero]
  have hgerm : L.presheaf.germ V.1 (genericPoint X) (genericPoint_mem V.1)
      (L.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op s) = 0 := by
    rw [← L.presheaf.germ_res_apply (homOfLE hWV) (genericPoint X)
      (genericPoint_mem (V.1 ⊓ U : X.Opens)), Scheme.Modules.map_map_le_top L s hWV, hW,
      map_zero]
  rw [map_zero]
  change (L.presheaf.germ ⊤ x hx) s = 0
  rw [← L.presheaf.germ_res_apply (homOfLE (show V.1 ≤ ⊤ from le_top)) x hxV,
    eq_zero_of_germ_genericPoint_eq_zero L V e hgerm, map_zero]

include L in
/-- Multiplication by a nonzero global section of an invertible module on an integral scheme is
injective on the functions on every open. -/
theorem eq_of_smul_map_le_top_eq_of_isIntegral (s : Γ(L, ⊤)) (hs : s ≠ 0)
    (T : X.Opens) {r t : Γ(X, T)}
    (hrt : r • L.presheaf.map (homOfLE (le_top : T ≤ ⊤)).op s =
      t • L.presheaf.map (homOfLE (le_top : T ≤ ⊤)).op s) : r = t := by
  apply TopCat.Presheaf.section_ext
    (⟨X.presheaf, X.IsSheaf⟩ : TopCat.Sheaf CommRingCat.{u} X.toTopCat) T r t
  intro x hx
  obtain ⟨U, hxU, hUT, ⟨e⟩⟩ := exists_affineOpens_linearEquiv_le X L x T hx
  have hUn : Nonempty (U.1 : X.Opens) := ⟨⟨x, hxU⟩⟩
  set a : Γ(X, U.1) := e (L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s) with hadef
  have ha : a ≠ 0 := by
    intro h0
    refine hs (eq_zero_of_map_le_top_eq_zero_of_isIntegral L s (U := U.1) (e.injective ?_))
    rw [map_zero, ← hadef, h0]
  have hres := congrArg (fun z : Γ(L, T) ↦ L.presheaf.map (homOfLE hUT).op z) hrt
  simp only [Scheme.Modules.map_smul, Scheme.Modules.map_map_le_top L s hUT] at hres
  have hcoord (q : Γ(X, U.1)) :
      e (q • L.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op s) = q * a := by
    rw [map_smul, hadef, smul_eq_mul]
  have hprod : (X.presheaf.map (homOfLE hUT).op).hom r * a =
      (X.presheaf.map (homOfLE hUT).op).hom t * a := by
    simpa only [hcoord] using congrArg e hres
  have : IsDomain Γ(X, U.1) := IsIntegral.component_integral U.1
  rw [← congrArg (fun φ ↦ φ r) (X.presheaf.germ_res (homOfLE hUT) x hxU),
    ← congrArg (fun φ ↦ φ t) (X.presheaf.germ_res (homOfLE hUT) x hxU)]
  exact congrArg (X.presheaf.germ U.1 x hxU).hom (mul_right_cancel₀ ha hprod)

include L in
/-- A nonzero global section of an invertible module on an integral scheme is regular. -/
theorem isRegularSection_of_eval_top_ne_zero (s : L.sections) (hs : s.eval (op ⊤) ≠ 0) :
    IsRegularSection X.sheaf.obj X.ringCatSheaf.property s := by
  have hreflect : Functor.ReflectsMonomorphisms (SheafOfModules.forget X.ringCatSheaf) :=
    Functor.reflectsMonomorphisms_of_faithful _
  refine hreflect.reflects (L.unitHomEquiv.symm s) ?_
  refine PresheafOfModules.mono_of_injective fun T r t hrt ↦ ?_
  refine eq_of_smul_map_le_top_eq_of_isIntegral L (s.eval (op ⊤)) hs T.unop ?_
  rwa [← Scheme.Modules.unitHomEquiv_symm_app_apply L s T.unop r,
    ← Scheme.Modules.unitHomEquiv_symm_app_apply L s T.unop t]

include L in
/-- The zero scheme of a nonzero global section of an invertible module on an integral scheme is an
effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_zeroScheme_of_ne_zero (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    DCAG.Divisors.IsEffectiveCartierDivisor (zeroScheme X L s) := by
  let t : L.sections := L.val.sectionsMk
    (fun U ↦ L.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
      intro U V f
      exact (ConcreteCategory.congr_hom (L.presheaf.map_comp (homOfLE le_top).op f) s).symm)
  have heval : t.eval (op ⊤) = s := by
    change L.presheaf.map (𝟙 (op ⊤)) s = s
    simp
  exact heval ▸ (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L t).mpr
    (isRegularSection_of_eval_top_ne_zero L t (by rwa [heval]))

end AlgebraicGeometry

end
