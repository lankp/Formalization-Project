/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/PseudoCoherentMap/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Relative
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
import Preliminaries.DerivedCategories.Resolution.ProjectiveDimensionTruncation
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Presentation

/-!
# Pseudo-coherent and perfect ring maps

A ring map `A → B` is *pseudo-coherent* when `B` is a quotient `A[x₁, …, xₙ] ⧸ I` of a polynomial
algebra such that the `A[x₁, …, xₙ]`-module `A[x₁, …, xₙ] ⧸ I` has a resolution by finite free
modules; it is *perfect* when in addition `B` has finite Tor dimension as an `A`-module.

## Main definitions

* `Algebra.PseudoCoherent` (Stacks 067H (1)), and `RingHom.PseudoCoherent`, the same notion for a
  ring homomorphism and the algebra structure it induces;
* `Algebra.Perfect` (Stacks 067H (2)) and `RingHom.Perfect`, in the same way.

## Main results

* `Algebra.PseudoCoherent.finitePresentation`: a pseudo-coherent algebra is finitely presented
  (Stacks 0682), hence of finite type (an instance);
* `Algebra.PseudoCoherent.nonempty_finiteFreeModuleResolution`: the resolution exists over every
  finite polynomial presentation, not only over the one the definition provides;
* `Algebra.PseudoCoherent.equiv`: pseudo-coherence is invariant under isomorphisms of algebras;
* `Algebra.pseudoCoherent_iff_exists_isModuleRelativelyPseudoCoherent`: the definition as
  Stacks 067H (1) words it, through relative pseudo-coherence (Stacks 065I).

## References

* [The Stacks Project, Definition 15.83.1 (067H)](https://stacks.math.columbia.edu/tag/067H)
* [The Stacks Project, Lemma 15.82.7 (0675)](https://stacks.math.columbia.edu/tag/0675)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

/-- An `A`-algebra `B` is *pseudo-coherent* if `B` is a quotient `A[x₁, …, xₙ] ⧸ I` of a
polynomial algebra such that the `A[x₁, …, xₙ]`-module `A[x₁, …, xₙ] ⧸ I` has a resolution by
finite free modules. -/
@[stacks 067H "(1)", mk_iff]
class Algebra.PseudoCoherent (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] : Prop where
  out : ∃ (n : ℕ) (α : MvPolynomial (Fin n) A →ₐ[A] B), Function.Surjective α ∧
    Nonempty (FiniteFreeModuleResolution (MvPolynomial (Fin n) A)
      (MvPolynomial (Fin n) A ⧸ RingHom.ker α))

namespace RingHom

/-- A ring homomorphism `f : A →+* B` is *pseudo-coherent* if `B`, with the algebra structure
induced by `f`, is a pseudo-coherent `A`-algebra in the sense of Stacks 067H (1). -/
@[algebraize]
def PseudoCoherent {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) :
    Prop :=
  @Algebra.PseudoCoherent A B _ _ f.toAlgebra

/-- For the structure map of an algebra, `RingHom.PseudoCoherent` is pseudo-coherence of the
algebra in the sense of Stacks 067H (1). -/
theorem pseudoCoherent_algebraMap {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] : PseudoCoherent (algebraMap A B) ↔ Algebra.PseudoCoherent A B := by
  rw [PseudoCoherent, toAlgebra_algebraMap]

/-- Stacks 067H (2) as worded, in certificate form: `A → B` is pseudo-coherent and `B`, regarded as
an `A`-module, has finite Tor dimension, read off the certified derived tensor product
`derivedTensor` on a model of `D(A)`. At every model and certificate it is `Algebra.Perfect A B`
(`Algebra.perfect_iff_pseudoCoherent_and_moduleHasFiniteTorDimension`); it is kept for the
statements that still take a certificate. -/
def IsPerfectRingMap
    (A : Type u) (B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (derivedTensor :
      DerivedCategory (ModuleCat.{u} A) ⥤
        DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A))
    (comparison : ∀ N : ModuleCat.{u} A,
      DerivedCategory.Q ⋙
          derivedTensor.flip.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N) ⟶
        (DCAG.TorAmplitude.tensorModuleRight N).mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ N : ModuleCat.{u} A,
      (derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N)).IsLeftDerivedFunctor
        (comparison N)
        (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))) : Prop :=
  Algebra.PseudoCoherent A B ∧
    DCAG.TorAmplitude.ModuleHasFiniteTorDimension derivedTensor comparison isLeftDerived
      (ModuleCat.of A B)

end RingHom

/-- An `A`-algebra `B` is *perfect* if `B` is a quotient `A[x₁, …, xₙ] ⧸ I` of a polynomial
algebra such that the `A[x₁, …, xₙ]`-module `A[x₁, …, xₙ] ⧸ I` has a resolution by finite free
modules and finite projective dimension. See also [SGA, 6 III 4.1]. -/
@[stacks 067H "(2)", mk_iff]
class Algebra.Perfect (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] :
    Prop where
  out : ∃ (n : ℕ) (α : MvPolynomial (Fin n) A →ₐ[A] B), Function.Surjective α ∧
    Nonempty (FiniteFreeModuleResolution (MvPolynomial (Fin n) A)
      (MvPolynomial (Fin n) A ⧸ RingHom.ker α)) ∧
    ∃ d : ℕ, HasProjectiveDimensionLE
      (ModuleCat.of (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) A ⧸ RingHom.ker α)) d

namespace RingHom

/-- A ring homomorphism `f : A →+* B` is *perfect* if `B`, with the algebra structure induced by
`f`, is a perfect `A`-algebra in the sense of Stacks 067H (2). -/
@[algebraize]
def Perfect {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  @Algebra.Perfect A B _ _ f.toAlgebra

/-- For the structure map of an algebra, `RingHom.Perfect` is perfectness of the algebra in the
sense of Stacks 067H (2). -/
theorem perfect_algebraMap {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] : Perfect (algebraMap A B) ↔ Algebra.Perfect A B := by
  rw [Perfect, toAlgebra_algebraMap]

end RingHom

namespace FiniteFreeModuleResolution

variable {R : Type u} [Ring R] {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- A resolution of `M` by finite free modules transported along a linear equivalence
`M ≃ₗ[R] N`: the same complex, with the augmentation followed by the equivalence. -/
noncomputable def ofLinearEquiv (F : FiniteFreeModuleResolution R M) (e : M ≃ₗ[R] N) :
    FiniteFreeModuleResolution R N where
  complex := F.complex
  hasHomology := F.hasHomology
  π := F.π ≫ (ChainComplex.single₀ (ModuleCat.{v} R)).map e.toModuleIso.hom
  quasiIso := have := F.quasiIso; inferInstance
  free := F.free
  finite := F.finite

/-- A module with a resolution by finite free modules is finitely presented: the augmentation maps
the finite free module in degree `0` onto it, with kernel the image of the finite module in
degree `1`. -/
theorem finitePresentation (F : FiniteFreeModuleResolution R M) :
    Module.FinitePresentation R M := by
  obtain ⟨⟨⟨C, _, π, _⟩, _⟩, _⟩ := F
  -- An opaque `P`, rather than a `let`, lets instance search find `Epi (P.π.f 0)`.
  obtain ⟨P, rfl⟩ : ∃ P : ProjectiveResolution (ModuleCat.of R M), P.complex = C :=
    ⟨{ complex := C, π }, rfl⟩
  exact (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
    (ModuleCat.of R M)).toLinearEquiv.finitePresentation_iff.1 <|
    Module.finitePresentation_of_free_of_surjective (P.π.f 0).hom
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)
      (P.exact₀.moduleCat_range_eq_ker ▸ Submodule.fg_range _)

end FiniteFreeModuleResolution

namespace Algebra.PseudoCoherent

section

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- The algebra content of Stacks 0682. A pseudo-coherent algebra is finitely presented, hence
of finite type (`Algebra.FiniteType.of_finitePresentation`). -/
instance (priority := 100) finitePresentation [h : PseudoCoherent A B] :
    FinitePresentation A B := by
  obtain ⟨n, α, hα, ⟨F⟩⟩ := h
  have := F.finitePresentation
  exact ⟨n, α, hα, Submodule.ker_mkQ (RingHom.ker α) ▸
    Module.FinitePresentation.fg_ker _ (Submodule.mkQ_surjective _)⟩

/-- The quotient of `A[x₁, …, x_k]` by the kernel of a surjection `γ` onto `B` is isomorphic, as
an `A[x₁, …, x_k]`-module, to any `A`-algebra `B'` isomorphic to `B`, made a module through the
composite. -/
private noncomputable def quotientKerLinearEquiv {B' : Type*} [CommRing B'] [Algebra A B']
    {k : ℕ} {γ : MvPolynomial (Fin k) A →ₐ[A] B} (hγ : Function.Surjective γ) (e : B ≃ₐ[A] B') :
    letI : Module (MvPolynomial (Fin k) A) B' := Module.compHom B' (e.toAlgHom.comp γ).toRingHom
    (MvPolynomial (Fin k) A ⧸ RingHom.ker γ) ≃ₗ[MvPolynomial (Fin k) A] B' :=
  letI : Module (MvPolynomial (Fin k) A) B' := Module.compHom B' (e.toAlgHom.comp γ).toRingHom
  { ((Ideal.quotientKerAlgEquivOfSurjective hγ).trans e).toLinearEquiv.toAddEquiv with
    map_smul' := fun p x ↦ by
      change ((Ideal.quotientKerAlgEquivOfSurjective hγ).trans e) (p • x) =
        e (γ p) * ((Ideal.quotientKerAlgEquivOfSurjective hγ).trans e) x
      rw [Algebra.smul_def, map_mul]
      simp }

/-- The resolution exists over every presentation (Stacks 065H). For every finite polynomial
presentation `α` of `B`, the `A[x₁, …, xₙ]`-module `A[x₁, …, xₙ] ⧸ ker α` has a resolution by finite
free modules, not only for the presentation that the definition provides. The algebra `B` is a
quotient of a polynomial algebra over `A`, hence `u`-small, and the presentations are compared on
`Shrink.{u} B` by `PseudoCoherence.nonempty_finiteFreeModuleResolution_iff_of_surjective`. -/
theorem nonempty_finiteFreeModuleResolution [h : PseudoCoherent A B] {n : ℕ}
    (α : MvPolynomial (Fin n) A →ₐ[A] B) (hα : Function.Surjective α) :
    Nonempty (FiniteFreeModuleResolution (MvPolynomial (Fin n) A)
      (MvPolynomial (Fin n) A ⧸ RingHom.ker α)) := by
  obtain ⟨n₀, α₀, hα₀, ⟨F₀⟩⟩ := h
  have : Small.{u} B := small_of_surjective hα₀
  let e := (Shrink.algEquiv A B).symm
  let : Module (MvPolynomial (Fin n₀) A) (Shrink.{u} B) :=
    Module.compHom _ (e.toAlgHom.comp α₀).toRingHom
  let : Module (MvPolynomial (Fin n) A) (Shrink.{u} B) :=
    Module.compHom _ (e.toAlgHom.comp α).toRingHom
  obtain ⟨G⟩ := (PseudoCoherence.nonempty_finiteFreeModuleResolution_iff_of_surjective
    (α := e.toAlgHom.comp α₀) (β := e.toAlgHom.comp α) (Shrink.{u} B)
    (e.surjective.comp hα₀) (e.surjective.comp hα)).mp
    ⟨F₀.ofLinearEquiv (quotientKerLinearEquiv hα₀ e)⟩
  exact ⟨G.ofLinearEquiv (quotientKerLinearEquiv hα e).symm⟩

/-- If `e : B ≃ₐ[A] B'` and `B` is pseudo-coherent over `A`, then so is `B'`. -/
theorem equiv {B' : Type*} [CommRing B'] [Algebra A B'] (h : PseudoCoherent A B)
    (e : B ≃ₐ[A] B') : PseudoCoherent A B' := by
  obtain ⟨n, α, hα, hF⟩ := h
  refine ⟨n, e.toAlgHom.comp α, e.surjective.comp hα, ?_⟩
  rwa [show RingHom.ker (e.toAlgHom.comp α) = RingHom.ker α by ext; simp]

end

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- When `A` and `B` live in one universe, the module `A[x₁, …, x_k] ⧸ ker γ` of the definition has
a resolution by finite free modules exactly when `B`, made an `A[x₁, …, x_k]`-module through `γ`,
has one. -/
theorem nonempty_finiteFreeModuleResolution_quotient_iff_compHom {k : ℕ}
    {γ : MvPolynomial (Fin k) A →ₐ[A] B} (hγ : Function.Surjective γ) :
    Nonempty (FiniteFreeModuleResolution (MvPolynomial (Fin k) A)
      (MvPolynomial (Fin k) A ⧸ RingHom.ker γ)) ↔
      letI : Module (MvPolynomial (Fin k) A) B := Module.compHom B γ.toRingHom
      Nonempty (FiniteFreeModuleResolution (MvPolynomial (Fin k) A) B) := by
  let : Module (MvPolynomial (Fin k) A) B := Module.compHom B γ.toRingHom
  exact ⟨fun ⟨F⟩ ↦ ⟨F.ofLinearEquiv (quotientKerLinearEquiv hγ AlgEquiv.refl)⟩,
    fun ⟨F⟩ ↦ ⟨F.ofLinearEquiv (quotientKerLinearEquiv hγ AlgEquiv.refl).symm⟩⟩

end Algebra.PseudoCoherent

namespace RingHom

/-- A pseudo-coherent ring homomorphism is of finite presentation; this is Stacks 0682 for ring
maps, stated for `RingHom.PseudoCoherent`. -/
theorem PseudoCoherent.finitePresentation {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] {f : A →+* B} (h : PseudoCoherent f) : f.FinitePresentation := by
  algebraize [f]
  exact Algebra.PseudoCoherent.finitePresentation

end RingHom

namespace Algebra

/-- Over a finite-type algebra, `A → B` is pseudo-coherent exactly when `B`, as a module over
itself, is pseudo-coherent relative to `A` (Stacks 0675). The right-hand side is read in the model
of the derived category that `PseudoCoherence.IsModuleRelativelyPseudoCoherent` fixes. -/
theorem pseudoCoherent_iff_isModuleRelativelyPseudoCoherent
    {A : Type u} {B : Type u} [CommRing A] [CommRing B] [Algebra A B] [FiniteType A B] :
    PseudoCoherent A B ↔
      PseudoCoherence.IsModuleRelativelyPseudoCoherent (R := A) (A := B) B := by
  rw [(PseudoCoherence.moduleRelativelyPseudoCoherent_iff_finiteness_and_resolutions
    (R := A) (A := B) B).2.2.2]
  refine ⟨fun h n α hα ↦ ?_, fun h ↦ ?_⟩
  · exact (PseudoCoherent.nonempty_finiteFreeModuleResolution_quotient_iff_compHom hα).mp
      (h.nonempty_finiteFreeModuleResolution α hα)
  · obtain ⟨n, α, hα⟩ := (FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := B)).mp ‹_›
    exact ⟨n, α, hα,
      (PseudoCoherent.nonempty_finiteFreeModuleResolution_quotient_iff_compHom hα).mpr (h n α hα)⟩

/-- Stacks 067H (1) as worded. A ring map `A → B` is pseudo-coherent exactly when it is of
finite type and `B`, as a module over itself, is pseudo-coherent relative to `A`. The right-hand
side is read in the model of the derived category that
`PseudoCoherence.IsModuleRelativelyPseudoCoherent` fixes. -/
theorem pseudoCoherent_iff_exists_isModuleRelativelyPseudoCoherent
    {A : Type u} {B : Type u} [CommRing A] [CommRing B] [Algebra A B] :
    PseudoCoherent A B ↔
      ∃ h : FiniteType A B,
        letI := h
        PseudoCoherence.IsModuleRelativelyPseudoCoherent (R := A) (A := B) B :=
  ⟨fun h ↦ ⟨inferInstance, pseudoCoherent_iff_isModuleRelativelyPseudoCoherent.mp h⟩,
    fun ⟨_, h⟩ ↦ pseudoCoherent_iff_isModuleRelativelyPseudoCoherent.mpr h⟩

end Algebra

namespace Algebra.Perfect

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

-- see Note [lower instance priority]
/-- A perfect algebra is pseudo-coherent: the presentation of the definition carries a resolution
by finite free modules. -/
instance (priority := 100) pseudoCoherent [h : Perfect A B] : PseudoCoherent A B := by
  obtain ⟨n, α, hα, hF, -⟩ := h
  exact ⟨n, α, hα, hF⟩

/-- If `e : B ≃ₐ[A] B'` and `B` is perfect over `A`, then so is `B'`. -/
theorem equiv {B' : Type*} [CommRing B'] [Algebra A B'] (h : Perfect A B)
    (e : B ≃ₐ[A] B') : Perfect A B' := by
  obtain ⟨n, α, hα, hF⟩ := h
  refine ⟨n, e.toAlgHom.comp α, e.surjective.comp hα, ?_⟩
  rwa [show RingHom.ker (e.toAlgHom.comp α) = RingHom.ker α by ext; simp]

end Algebra.Perfect

namespace Algebra

/-- Let `A` and `B` be in one universe.  Then `B` is perfect over `A` if and only if it is
pseudo-coherent and, for some presentation `α : A[x₁, …, xₙ] → B`, the `A[x₁, …, xₙ]`-module `B` has
a finite resolution by finite projective modules. -/
theorem perfect_iff_pseudoCoherent_and_exists_finite_projective_resolution {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] :
    Perfect A B ↔ PseudoCoherent A B ∧
      ∃ (n : ℕ) (α : MvPolynomial (Fin n) A →ₐ[A] B), Function.Surjective α ∧
        letI : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
        ∃ (d : ℕ) (F : ModuleResolution (MvPolynomial (Fin n) A) B),
          (∀ i, Module.Finite (MvPolynomial (Fin n) A) (F.complex.X i) ∧
            Module.Projective (MvPolynomial (Fin n) A) (F.complex.X i)) ∧
          ∀ i, d < i → IsZero (F.complex.X i) := by
  constructor
  · rintro ⟨n, α, hα, ⟨F⟩, d, hd⟩
    let : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
    let e : (MvPolynomial (Fin n) A ⧸ RingHom.ker α) ≃ₗ[MvPolynomial (Fin n) A] B :=
      PseudoCoherent.quotientKerLinearEquiv hα AlgEquiv.refl
    obtain ⟨G, hG, hGd⟩ :=
      (F.ofLinearEquiv e).exists_finite_projective_resolution_of_hasProjectiveDimensionLE
        (fun i ↦ ⟨(F.ofLinearEquiv e).finite i, have := (F.ofLinearEquiv e).free i; inferInstance⟩)
        (hasProjectiveDimensionLT_of_iso e.toModuleIso (d + 1))
    exact ⟨⟨n, α, hα, ⟨F⟩⟩, n, α, hα, d, G, hG, hGd⟩
  · rintro ⟨h, n, α, hα, d, F, hF, hFd⟩
    let : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
    let e : (MvPolynomial (Fin n) A ⧸ RingHom.ker α) ≃ₗ[MvPolynomial (Fin n) A] B :=
      PseudoCoherent.quotientKerLinearEquiv hα AlgEquiv.refl
    have := F.hasProjectiveDimensionLE (fun i ↦ (hF i).2) hFd
    exact ⟨n, α, hα, h.nonempty_finiteFreeModuleResolution α hα, d,
      hasProjectiveDimensionLT_of_iso e.toModuleIso.symm (d + 1)⟩

end Algebra
