/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/MeromorphicOrder/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# Generators of the stalks of a module of rank one

Let `L` be a module on a scheme `X`. A stalk basis of `L` at `x` is a basis of `L_x` with one
element, and `L` is trivialized near `x` if a section over a neighbourhood of `x` gives a stalk
basis at each of its points.

## Main definitions

* `DCAG.Divisors.IsStalkBasis`: `m` is a stalk basis of the `𝒪_X`-module `L` at `x` when
  multiplication by `m` is a bijection `𝒪_{X, x} → L_x`, that is, when `m` is a basis of the free
  rank-one `𝒪_{X, x}`-module `L_x`.
* `DCAG.Divisors.IsTrivializedNear`: `L` is trivialized near `x` when some open neighbourhood `W` of
  `x` carries a section of `L` whose germ at every point of `W` is a stalk basis there.

## Main results

* `AlgebraicGeometry.Scheme.Modules.germ_smul`: the germ map of an `𝒪_X`-module is semilinear over
  the germ map of the structure sheaf.
* `DCAG.Divisors.IsStalkBasis.smul_of_isUnit`: a unit multiple of a stalk basis is a stalk basis.
* `DCAG.Divisors.isStalkBasis_germ_of_bijective_smul`: a section `e` of `L` over `W` such that
  `c ↦ c • e|_V` is a bijection `Γ(X, V) → Γ(L, V)` for every open `V ≤ W` has a stalk basis for its
  germ at every point of `W`.

## References

* [Stacks Project, Tag 02SF](https://stacks.math.columbia.edu/tag/02SF)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (L : X.Modules)

/-- The germ map of an `𝒪_X`-module is semilinear over the germ map of the structure sheaf. -/
theorem germ_smul {U : X.Opens} {y : X} (hy : y ∈ U) (r : Γ(X, U)) (t : Γ(L, U)) :
    L.presheaf.germ U y hy (r • t) = X.presheaf.germ U y hy r • L.presheaf.germ U y hy t :=
  PresheafOfModules.germ_smul L.val y U hy r t

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.Divisors

variable {X : Scheme.{u}} (L : X.Modules)

/-- `m` is a stalk basis of the `𝒪_X`-module `L` at `x` when multiplication by `m` is a bijection
`𝒪_{X, x} → L_x`, that is, when `m` is a basis of the free rank-one `𝒪_{X, x}`-module `L_x`. -/
def IsStalkBasis (x : X) (m : L.presheaf.stalk x) : Prop :=
  Function.Bijective fun r : X.presheaf.stalk x ↦ r • m

variable {L}

/-- A unit multiple of a stalk basis is a stalk basis. -/
theorem IsStalkBasis.smul_of_isUnit {x : X} {m : L.presheaf.stalk x} (hm : IsStalkBasis L x m)
    {u : X.presheaf.stalk x} (hu : IsUnit u) : IsStalkBasis L x (u • m) := by
  obtain ⟨w, huw, hwu⟩ := isUnit_iff_exists.mp hu
  refine ⟨fun r r' hrr' ↦ ?_, fun n ↦ ?_⟩
  · replace hrr' : r • u • m = r' • u • m := hrr'
    rw [smul_smul, smul_smul] at hrr'
    exact hu.mul_left_inj.mp (hm.injective hrr')
  · obtain ⟨r, hr⟩ := hm.surjective n
    replace hr : r • m = n := hr
    refine ⟨r * w, ?_⟩
    change (r * w) • u • m = n
    rwa [smul_smul, mul_assoc, hwu, mul_one]

/-- `L` is trivialized near `x` when some open neighbourhood `W` of `x` carries a section of `L`
whose germ at every point of `W` is a stalk basis there. -/
def IsTrivializedNear (L : X.Modules) (x : X) : Prop :=
  ∃ W : X.Opens, x ∈ W ∧ ∃ t : Γ(L, W),
    ∀ (y : X) (hy : y ∈ W), IsStalkBasis L y (L.presheaf.germ W y hy t)

/-- If `c ↦ c • e|_V` is a bijection `Γ(X, V) → Γ(L, V)` for every open `V ≤ W`, then no nonzero
element of a stalk of `𝒪_X` at a point of `W` kills the germ of `e`. -/
private theorem injective_smul_germ_of_bijective_smul {W : X.Opens} (e : Γ(L, W))
    (h : ∀ V : X.Opens, ∀ hV : V ≤ W,
      Function.Bijective fun c : Γ(X, V) ↦ c • L.presheaf.map (homOfLE hV).op e)
    (y : X) (hy : y ∈ W) :
    Function.Injective fun r : X.presheaf.stalk y ↦ r • L.presheaf.germ W y hy e := by
  intro r r' hrr'
  replace hrr' : r • L.presheaf.germ W y hy e = r' • L.presheaf.germ W y hy e := hrr'
  obtain ⟨U, hUW, hyU, c, hc⟩ := X.presheaf.exists_le_germ_eq r hy
  obtain ⟨V, hVU, hyV, d', hd'⟩ := X.presheaf.exists_le_germ_eq r' hyU
  have hVW : V ≤ W := hVU.trans hUW
  set d : Γ(X, V) := X.presheaf.map (homOfLE hVU).op c with hd
  have hdr : X.presheaf.germ V y hyV d = r := by
    rw [hd, X.presheaf.germ_res_apply _ y hyV c]; exact hc
  have key : L.presheaf.germ V y hyV (d • L.presheaf.map (homOfLE hVW).op e) =
      L.presheaf.germ V y hyV (d' • L.presheaf.map (homOfLE hVW).op e) := by
    rw [Scheme.Modules.germ_smul L hyV, Scheme.Modules.germ_smul L hyV,
      L.presheaf.germ_res_apply _ y hyV e, hdr, hd']
    exact hrr'
  obtain ⟨V', hyV', iV, iV', hV'⟩ := L.presheaf.germ_eq y hyV hyV _ _ key
  cases Subsingleton.elim iV iV'
  have hV'W : V' ≤ W := le_trans (leOfHom iV) hVW
  have hres : ∀ f : Γ(X, V), L.presheaf.map iV.op (f • L.presheaf.map (homOfLE hVW).op e) =
      X.presheaf.map iV.op f • L.presheaf.map (homOfLE hV'W).op e := by
    intro f
    rw [Scheme.Modules.map_smul]
    exact congrArg _ (ConcreteCategory.congr_hom
      (L.presheaf.map_comp (homOfLE hVW).op iV.op) e).symm
  rw [hres, hres] at hV'
  have := h V' hV'W |>.injective hV'
  rw [← hdr, ← hd', ← X.presheaf.germ_res_apply iV y hyV' d,
    ← X.presheaf.germ_res_apply iV y hyV' d', this]

/-- A section `e` of `L` over `W` such that `c ↦ c • e|_V` is a bijection `Γ(X, V) → Γ(L, V)` for
every open `V ≤ W` has a stalk basis for its germ at every point of `W`. -/
theorem isStalkBasis_germ_of_bijective_smul {W : X.Opens} (e : Γ(L, W))
    (h : ∀ V : X.Opens, ∀ hV : V ≤ W,
      Function.Bijective fun c : Γ(X, V) ↦ c • L.presheaf.map (homOfLE hV).op e)
    (y : X) (hy : y ∈ W) : IsStalkBasis L y (L.presheaf.germ W y hy e) := by
  refine ⟨injective_smul_germ_of_bijective_smul e h y hy, ?_⟩
  intro m
  obtain ⟨V, hVW, hyV, g, hg⟩ := L.presheaf.exists_le_germ_eq m hy
  obtain ⟨c, hc⟩ := h V hVW |>.surjective g
  replace hc : c • L.presheaf.map (homOfLE hVW).op e = g := hc
  refine ⟨X.presheaf.germ V y hyV c, ?_⟩
  change X.presheaf.germ V y hyV c • L.presheaf.germ W y hy e = m
  rw [← L.presheaf.germ_res_apply (homOfLE hVW) y hyV e, ← Scheme.Modules.germ_smul L hyV, hc,
    hg]

end DCAG.Divisors
