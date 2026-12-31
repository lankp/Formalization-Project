/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FinitePresentation/Relative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.FinitePresentation

/-!
# Modules finitely presented relative to a base ring

Let `R → A` be a ring map of finite type.  An `A`-module is *finitely presented relative to `R`* if
it is finitely presented over `R[x_1, …, x_n]` for a surjection `R[x_1, …, x_n] → A`.

## Main definitions

* `Module.FinitePresentationRel`: `M` is finitely presented over `R[x_1, …, x_n]` for some `α`.
* `Module.FinitePresentationRel.AllPresentations`: the same for every `α`.
* `Module.FinitePresentationRel.AllFPCovers`: the same for every finitely presented `R`-algebra that
  surjects onto `A`.

## Main results

* `Module.FinitePresentationRel.finitePresentation`: a module finitely presented relative to `R` is
  a finitely presented `A`-module.
* `Module.finitePresentationRel_iff`: the converse, if `A` is a finitely presented `R`-algebra.

## References

* [Stacks Project, Tag 05GY](https://stacks.math.columbia.edu/tag/05GY)
* [Stacks Project, Tag 05GZ](https://stacks.math.columbia.edu/tag/05GZ)
-/

@[expose] public section

universe u

/-- `M` is *finitely presented relative to `R`*: for some surjective `R`-algebra map
`α : R[x_1, …, x_n] → A`, the module `M` viewed over `R[x_1, …, x_n]` via `α` is finitely
presented. -/
@[stacks 05GZ]
def Module.FinitePresentationRel (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  ∃ (n : ℕ) (α : MvPolynomial (Fin n) R →ₐ[R] A), Function.Surjective α ∧
    @Module.FinitePresentation (MvPolynomial (Fin n) R) M _ _ (Module.compHom M α.toRingHom)

/-- For every surjective `R`-algebra map `α : R[x_1, …, x_n] → A`, the module `M` viewed over
`R[x_1, …, x_n]` via `α` is finitely presented [Stacks, Tag 05GY, (2)]. -/
def Module.FinitePresentationRel.AllPresentations (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  ∀ (n : ℕ) (α : MvPolynomial (Fin n) R →ₐ[R] A), Function.Surjective α →
    @Module.FinitePresentation (MvPolynomial (Fin n) R) M _ _ (Module.compHom M α.toRingHom)

/-- For every finitely presented `R`-algebra `A'` and every surjective `R`-algebra map
`π : A' → A`, the module `M` viewed over `A'` via `π` is finitely presented
[Stacks, Tag 05GY, (3)]. -/
def Module.FinitePresentationRel.AllFPCovers (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  ∀ (A' : Type u) [CommRing A'] [Algebra R A'], Algebra.FinitePresentation R A' →
    ∀ (π : A' →ₐ[R] A), Function.Surjective π →
      @Module.FinitePresentation A' M _ _ (Module.compHom M π.toRingHom)

/-- If `S` and `T` act on `N` compatibly with a ring map `f : S → T`, then `N` is a scalar tower
over `S` and `T`, where `T` is an `S`-algebra via `f`. -/
private theorem isScalarTower_of_smul_eq {S T N : Type*} [CommRing S] [CommRing T]
    [AddCommGroup N] [Module S N] [Module T N] (f : S →+* T)
    (h : ∀ (s : S) (n : N), s • n = f s • n) :
    letI := f.toAlgebra
    IsScalarTower S T N :=
  letI := f.toAlgebra
  ⟨fun s t n ↦ by
    rw [Algebra.smul_def, mul_smul]
    exact (h _ _).symm⟩

/-- If `f : S → T` is surjective and the `T`-module `N` is finitely presented over `S`, then it is
finitely presented over `T`. -/
theorem Module.finitePresentation_of_compHom {S T N : Type*} [CommRing S] [CommRing T]
    [AddCommGroup N] [Module T N] (f : S →+* T) (hf : Function.Surjective f)
    (h : @Module.FinitePresentation S N _ _ (Module.compHom N f)) :
    Module.FinitePresentation T N := by
  let _ : Algebra S T := f.toAlgebra
  let _ : Module S N := Module.compHom N f
  have : IsScalarTower S T N := isScalarTower_of_smul_eq f fun _ _ ↦ rfl
  have : Module.FinitePresentation S N := h
  have : Module.Finite S T := Module.Finite.of_surjective (Algebra.linearMap S T) hf
  have : Module.Finite T N := Module.Finite.of_restrictScalars_finite S T N
  obtain ⟨t, g, hg⟩ := Module.Finite.exists_fin' T N
  have hker : (Submodule.restrictScalars S (LinearMap.ker g)).FG := by
    rw [← LinearMap.ker_restrictScalars S g]
    exact Module.FinitePresentation.fg_ker (g.restrictScalars S) hg
  exact (Module.FinitePresentation.fg_ker_iff g hg).mp (Submodule.FG.of_restrictScalars S hker)

/-- If `f : S → T` is surjective with finitely generated kernel, a finitely presented `T`-module is
finitely presented over `S`. -/
theorem Module.finitePresentation_compHom {S T N : Type*} [CommRing S] [CommRing T]
    [AddCommGroup N] [Module T N] (f : S →+* T) (hf : Function.Surjective f)
    (hfg : (RingHom.ker f).FG) [Module.FinitePresentation T N] :
    @Module.FinitePresentation S N _ _ (Module.compHom N f) := by
  let _ : Algebra S T := f.toAlgebra
  let _ : Module S N := Module.compHom N f
  have : IsScalarTower S T N := isScalarTower_of_smul_eq f fun _ _ ↦ rfl
  have : Module.FinitePresentation S T :=
    Module.finitePresentation_of_surjective (Algebra.linearMap S T) hf hfg
  exact Module.FinitePresentation.trans S N T

/-- If `p : S → T` is surjective with finitely generated kernel and the `U`-module `N` is finitely
presented over `T` via `g : T → U`, then it is finitely presented over `S` via `g ∘ p`. -/
theorem Module.finitePresentation_compHom_comp {S T U N : Type*} [CommRing S] [CommRing T]
    [CommRing U] [AddCommGroup N] [Module U N] (g : T →+* U) (p : S →+* T)
    (hp : Function.Surjective p) (hfg : (RingHom.ker p).FG)
    (h : @Module.FinitePresentation T N _ _ (Module.compHom N g)) :
    @Module.FinitePresentation S N _ _ (Module.compHom N (g.comp p)) := by
  let _ : Algebra S T := p.toAlgebra
  let _ : Module T N := Module.compHom N g
  let _ : Module S N := Module.compHom N (g.comp p)
  have : IsScalarTower S T N := isScalarTower_of_smul_eq p fun _ _ ↦ rfl
  have : Module.FinitePresentation T N := h
  have : Module.FinitePresentation S T :=
    Module.finitePresentation_of_surjective (Algebra.linearMap S T) hp hfg
  exact Module.FinitePresentation.trans S N T

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {M : Type*} [AddCommGroup M] [Module A M]

/-- A module finitely presented relative to `R` is a finitely presented `A`-module. -/
@[stacks 05GY "the last sentence"]
theorem Module.FinitePresentationRel.finitePresentation
    (h : Module.FinitePresentationRel R A M) : Module.FinitePresentation A M := by
  obtain ⟨n, α, hα, hfp⟩ := h
  exact Module.finitePresentation_of_compHom α.toRingHom hα hfp

/-- If `A` is a finitely presented `R`-algebra, then an `A`-module is finitely presented relative
to `R` exactly when it is a finitely presented `A`-module. -/
theorem Module.finitePresentationRel_iff [Algebra.FinitePresentation R A] :
    Module.FinitePresentationRel R A M ↔ Module.FinitePresentation A M := by
  refine ⟨Module.FinitePresentationRel.finitePresentation, fun h ↦ ?_⟩
  obtain ⟨n, α, hαsurj, hαker⟩ := Algebra.FinitePresentation.out (R := R) (A := A)
  exact ⟨n, α, hαsurj, Module.finitePresentation_compHom α.toRingHom hαsurj hαker⟩
