/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleQuasiAffinePullback/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Basic

/-!
# Pullback of an ample module along a quasi-affine morphism

Let `M` be an ample invertible module on `S` and `f : X ⟶ S` a quasi-affine morphism. By [Stacks,
Tag 0892 (2)] the pullback `f^* M` is ample.

## Main definitions

* `DCAG.AmpleQuasiAffinePullback.BasicOpenIsPow`: the basic open of a function on a nonvanishing
  locus of a power of `L` is again such a nonvanishing locus.

## Main results

* `DCAG.AmpleQuasiAffinePullback.exists_isAffineOpen_basicOpen_of_isQuasiAffine`: every point of a
  quasi-affine open lies in the basic open, affine, of a function on it.
* `DCAG.AmpleQuasiAffinePullback.isAmple_modulePullback_of_isQuasiAffineHom`: the pullback along a
  quasi-affine morphism is ample, if `BasicOpenIsPow` holds for `f^* M`.

## References

* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01SK](https://stacks.math.columbia.edu/tag/01SK)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 0B3E](https://stacks.math.columbia.edu/tag/0B3E)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory

universe u

namespace DCAG.AmpleQuasiAffinePullback

/-! ### Affine basic opens -/

/-- Every point of a quasi-affine open `U` lies in the basic open, affine, of a function on `U`. -/
theorem exists_isAffineOpen_basicOpen_of_isQuasiAffine {X : Scheme.{u}} (U : X.Opens)
    (hU : U.toScheme.IsQuasiAffine) {x : X} (hx : x ∈ U) :
    ∃ g : Γ(X, U), IsAffineOpen (X.basicOpen g) ∧ x ∈ X.basicOpen g := by
  have := hU
  obtain ⟨-, ⟨-, ⟨t, ht, rfl⟩, rfl⟩, hxt, -⟩ :=
    (Scheme.IsQuasiAffine.isBasis_basicOpen U.toScheme).exists_subset_of_mem_open
      (Set.mem_univ (⟨x, hx⟩ : U.toScheme)) isOpen_univ
  have himg := Scheme.Opens.ι_image_basicOpen' (U := U) t
  refine ⟨X.presheaf.map (eqToHom U.ι_image_top.symm).op t, ?_, ?_⟩
  · rw [← himg, Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion]
    exact ht
  · rw [← himg]
    exact ⟨⟨x, hx⟩, hxt, rfl⟩

/-! ### Basic opens as nonvanishing loci -/

/-- For every global section `s` of a positive power of `L` and every function `g` on the
nonvanishing locus `X_s`, the basic open of `g` is the nonvanishing locus of a global section of a
positive power of `L`. -/
def BasicOpenIsPow (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L] : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
    ∀ g : Γ(X, powNonvanishingOpen X L n s), ∃ m : ℕ, 1 ≤ m ∧
      ∃ t : Γ(tensorPowModule X L (m : ℤ), ⊤),
        powNonvanishingOpen X L m t = X.basicOpen g

/-- `BasicOpenIsPow` implies the same statement for affine nonvanishing loci. -/
theorem basicOpenIsPowNonvanishing (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]
    (h : BasicOpenIsPow X L) : DCAG.AmplePullback.BasicOpenIsPowNonvanishing X L :=
  fun n hn s _ g ↦ h n hn s g

/-! ### Pullback -/

section Part2

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules) [IsInvertibleModule S M]

/-- Let `f : X ⟶ S` be quasi-affine and `M` ample on `S`, and let `BasicOpenIsPow` hold for `f^* M`.
Then `f^* M` is ample ([Stacks, Tag 0892 (2)]). -/
theorem isAmple_modulePullback_of_isQuasiAffineHom [IsQuasiAffineHom f]
    (hext : BasicOpenIsPow X ((modulePullback f.toLRSHom.toShHom).obj M))
    (hM : IsAmple S M) :
    IsAmple X ((modulePullback f.toLRSHom.toShHom).obj M) := by
  have hS : CompactSpace S := DCAG.Ample.IsAmple.compactSpace S M hM
  have hX : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  refine (isAmple_iff_forall_affine_nonvanishingOpen X _).mpr ⟨hX, fun x ↦ ?_⟩
  obtain ⟨m, hm, t, haff, hfx⟩ := IsAmple.exists_affine_nonvanishingOpen S M hM (f.base x)
  have heq := DCAG.AmplePullback.powNonvanishingOpen_pullbackPowSection f M m t
  have hqa : (powNonvanishingOpen X ((modulePullback f.toLRSHom.toShHom).obj M) m
      (DCAG.NonvanishingPullback.pullbackPowSection f M m t)).toScheme.IsQuasiAffine := by
    rw [heq]
    exact IsQuasiAffineHom.isQuasiAffine_preimage _ haff
  have hx : x ∈ powNonvanishingOpen X ((modulePullback f.toLRSHom.toShHom).obj M) m
      (DCAG.NonvanishingPullback.pullbackPowSection f M m t) := by
    rwa [heq]
  obtain ⟨g, hgaff, hxg⟩ := exists_isAffineOpen_basicOpen_of_isQuasiAffine _ hqa hx
  obtain ⟨m', hm', t', ht'⟩ := hext m hm _ g
  exact ⟨m', hm', t', by rwa [ht'], by rwa [ht']⟩

end Part2

end DCAG.AmpleQuasiAffinePullback
