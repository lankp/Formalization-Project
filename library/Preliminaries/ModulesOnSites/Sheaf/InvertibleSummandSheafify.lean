/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleSummandSheafify.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleLocalSummand
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible

/-!
# Invertible sheaves of modules are locally direct summands of finite free ones

Let `O` be a sheaf of commutative rings on a site and `L` an invertible sheaf of `O`-modules.

## Main definitions

* `DCAG.SheafOfModules.slicePairing`: the restriction of a pairing `Lp ⊗ Np ⟶ O` to a slice.
* `DCAG.SheafOfModules.sliceSection`: a section over `V` as a global section of the restriction to
  the slice over `V`.

## Main results

* `DCAG.SheafOfModules.isLocallyInjective_of_universal`: a morphism from a presheaf of modules to a
  sheaf of modules is locally injective if every morphism to a sheaf of modules factors uniquely
  through it.
* `DCAG.SheafOfModules.exists_locallyBijective_pairing`: there is a locally bijective pairing `L.val
  ⊗ Np ⟶ O` of presheaves of modules.

## References

* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory
open DCAG (ringPresheaf)

open scoped TensorProduct

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Universal

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J RingCat.{w}}

/-- A universal map into a sheaf of modules is locally injective. -/
theorem isLocallyInjective_of_universal {K : PresheafOfModules.{w} R.obj}
    {A : SheafOfModules.{w} R} (ψ : K ⟶ A.val)
    (h : ∀ S : SheafOfModules.{w} R, Function.Bijective fun g : A ⟶ S => ψ ≫ g.val) :
    PresheafOfModules.IsLocallyInjective J ψ := by
  set η : K ⟶ ((PresheafOfModules.sheafification (𝟙 R.obj)).obj K).val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app K with hη
  obtain ⟨k, hk⟩ := (h ((PresheafOfModules.sheafification (𝟙 R.obj)).obj K)).surjective η
  have hinst : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R.obj).map η) :=
    inferInstanceAs
      (Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J K.presheaf))
  refine Presheaf.isLocallyInjective_of_isLocallyInjective_fac J
    (ψ := (PresheafOfModules.toPresheaf R.obj).map k.val)
    (φψ := (PresheafOfModules.toPresheaf R.obj).map η) ?_
  rw [← Functor.map_comp]
  exact (PresheafOfModules.toPresheaf R.obj).congr_map hk

end Universal

section Pairing

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {hO : Presheaf.IsSheaf J
    (ringPresheaf O)}

/-- An invertible sheaf of modules admits a locally bijective pairing with some presheaf of
modules. -/
theorem exists_locallyBijective_pairing
    {Lp : PresheafOfModules.{w} (ringPresheaf
      O)}
    (hLp : Presheaf.IsSheaf J Lp.presheaf)
    (hL : IsInvertible O hO (⟨Lp, hLp⟩ : SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))) :
    ∃ (Np : PresheafOfModules.{w} (ringPresheaf
      O))
      (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
        (ringPresheaf O))),
      PresheafOfModules.IsLocallySurjective J ψ ∧
        PresheafOfModules.IsLocallyInjective J ψ := by
  obtain ⟨F, hF, ⟨a⟩⟩ := hL.exists_tensorFunctor
  have := hF
  set N := F.objPreimage (SheafOfModules.unit
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) with hN
  set e := F.objObjPreimageIso (SheafOfModules.unit
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) with he
  have huniv : ∀ S : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
    hO), Function.Bijective fun g : SheafOfModules.unit
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⟶ S =>
        (a.ι.app N ≫ e.hom.val) ≫ g.val := by
    intro S
    have hb : Function.Bijective
        (fun g : SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
          hO) ⟶ S => e.hom ≫ g) := by
      refine ⟨fun g₁ g₂ hg => ?_, fun f => ⟨e.inv ≫ f, ?_⟩⟩
      · simpa using congrArg (fun t => e.inv ≫ t) hg
      · simp
    have hfun : (fun g : SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⟶ S =>
          (a.ι.app N ≫ e.hom.val) ≫ g.val)
        = (fun f : F.obj N ⟶ S => a.ι.app N ≫ (SheafOfModules.forget
              (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)).map f) ∘
          (fun g => e.hom ≫ g) := by
      funext g
      exact Category.assoc _ _ _
    rw [hfun]
    exact (a.bijective N S).comp hb
  exact ⟨N.val, a.ι.app N ≫ e.hom.val,
    isLocallySurjective_of_universal (A := SheafOfModules.unit _) _ huniv,
    isLocallyInjective_of_universal (A := SheafOfModules.unit _) _ huniv⟩

end Pairing

section Slice

variable {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- The restriction of a locally surjective morphism to a slice is locally surjective. -/
lemma isLocallySurjective_sliceFunctor_map (V : C)
    {Lp Np : PresheafOfModules.{w} (ringPresheaf
      O)} (ψ : Lp ⟶ Np)
    [PresheafOfModules.IsLocallySurjective J ψ] :
    PresheafOfModules.IsLocallySurjective (J.over V) ((sliceFunctor (O := O) V).map ψ) :=
  Presheaf.isLocallySurjective_whisker (J.over V) J (Over.forget V)
    ((PresheafOfModules.toPresheaf _).map ψ)

/-- The restriction of a locally injective morphism to a slice is locally injective. -/
lemma isLocallyInjective_sliceFunctor_map (V : C)
    {Lp Np : PresheafOfModules.{w} (ringPresheaf
      O)} (ψ : Lp ⟶ Np)
    [PresheafOfModules.IsLocallyInjective J ψ] :
    PresheafOfModules.IsLocallyInjective (J.over V) ((sliceFunctor (O := O) V).map ψ) :=
  Presheaf.isLocallyInjective_whisker (J.over V) J (Over.forget V)
    ((PresheafOfModules.toPresheaf _).map ψ)

/-- The restriction of a pairing `Lp ⊗ Np ⟶ O` to a slice site. -/
noncomputable def slicePairing (V : C)
    {Lp Np : PresheafOfModules.{w} (ringPresheaf
      O)}
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O))) :
    (sliceFunctor (O := O) V).obj Lp ⊗ (sliceFunctor (O := O) V).obj Np ⟶
      𝟙_ (PresheafOfModules.{w}
        (ringPresheaf ((Over.forget V).op ⋙ O)))
          :=
  (Functor.Monoidal.μIso (sliceFunctor (O := O) V) Lp Np).hom ≫
    (sliceFunctor (O := O) V).map ψ ≫ (Functor.Monoidal.εIso (sliceFunctor (O := O) V)).inv

/-- The restriction of a locally surjective pairing to a slice site is locally surjective. -/
instance isLocallySurjective_slicePairing (V : C)
    {Lp Np : PresheafOfModules.{w} (ringPresheaf
      O)}
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    [PresheafOfModules.IsLocallySurjective J ψ] :
    PresheafOfModules.IsLocallySurjective (J.over V) (slicePairing V ψ) := by
  have h := isLocallySurjective_sliceFunctor_map (J := J) (O := O) V ψ
  dsimp only [slicePairing, PresheafOfModules.IsLocallySurjective]
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The restriction of a locally injective pairing to a slice site is locally injective. -/
instance isLocallyInjective_slicePairing (V : C)
    {Lp Np : PresheafOfModules.{w} (ringPresheaf
      O)}
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    [PresheafOfModules.IsLocallyInjective J ψ] :
    PresheafOfModules.IsLocallyInjective (J.over V) (slicePairing V ψ) := by
  have h := isLocallyInjective_sliceFunctor_map (J := J) (O := O) V ψ
  dsimp only [slicePairing, PresheafOfModules.IsLocallyInjective]
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- A section over `V` of a presheaf of modules is a global section of its restriction to the
slice site over `V`. -/
noncomputable def sliceSection (V : C)
    {Lp : PresheafOfModules.{w} (ringPresheaf
      O)} (a : Lp.obj (op V)) :
    ((sliceFunctor (O := O) V).obj Lp).sections :=
  PresheafOfModules.sectionsMk (fun W => Lp.map (W.unop.hom).op a) (fun {W W'} f => by
    change Lp.map (f.unop.left).op (Lp.map (W.unop.hom).op a) = Lp.map (W'.unop.hom).op a
    rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w f.unop])

/-- The values of `sliceSection V a` are the restrictions of `a`. -/
@[simp]
lemma sliceSection_eval (V : C)
    {Lp : PresheafOfModules.{w} (ringPresheaf
      O)} (a : Lp.obj (op V))
    (W : (Over V)ᵒᵖ) :
    (sliceSection V a).eval W = Lp.map (W.unop.hom).op a := rfl

end Slice

section Main

/-- Every element of a tensor product is a sum of `n` pure tensors for some `n : ℕ`. -/
lemma exists_fin_tmul_eq {Rg : Type*} [CommRing Rg] {M N : Type*} [AddCommGroup M] [Module Rg M]
    [AddCommGroup N] [Module Rg N] (t : M ⊗[Rg] N) :
    ∃ (n : ℕ) (x : Fin n → M) (y : Fin n → N), ∑ j, x j ⊗ₜ[Rg] y j = t := by
  classical
  have ht : t ∈ Submodule.span Rg {z : M ⊗[Rg] N | ∃ a b, a ⊗ₜ[Rg] b = z} := by
    rw [TensorProduct.span_tmul_eq_top]; exact Submodule.mem_top
  obtain ⟨n, cf, g, hg⟩ := Submodule.mem_span_set'.mp ht
  choose a b hab using fun j => (g j).2
  refine ⟨n, fun j => cf j • a j, b, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hab j]
  exact TensorProduct.smul_tmul' _ _ _

end Main

end DCAG.SheafOfModules

end
