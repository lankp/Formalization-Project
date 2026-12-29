/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleSummandSheafify.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleLocalSummand
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Preliminaries.Tags.StacksAttribute

/-!
# Invertible modules are locally direct summands of finite free modules

Let `O` be a sheaf of commutative rings on a site `(C, J)` and let `L` be an invertible sheaf of
`O`-modules, i.e. one for which tensoring is an equivalence of the category of sheaves of
`O`-modules. Stacks Tag 0B8N (b) asserts that every object `U` of `C` admits a covering
`{V i → U}` on whose members `L` restricts to a direct summand of a finite free module. This file
proves that statement.

The ingredients that are purely algebraic — the fact that a universal map into a sheaf of modules
is locally surjective, and the splitting produced by a dual basis for the tensor pairing — are in
`library/Preliminaries/ModulesOnSites/Sheaf/InvertibleLocalSummand.lean`. What this file adds
is the local *injectivity* of the universal map, the comparison of a tensor product of presheaves of
modules with the tensor product of its restrictions to a slice site, and the assembly.

## Main definitions

* `DCAG.SheafOfModules.slicePairing`: the restriction of a pairing
  `Lp ⊗ Np ⟶ O` to a slice site, formed with the monoidal comparison maps of `sliceFunctor`.
* `DCAG.SheafOfModules.sliceSection`: a section over `V` of a presheaf of modules, viewed as a
  global section of its restriction to the slice site over `V`.

## Main results

* `DCAG.SheafOfModules.isLocallyInjective_of_universal`: a morphism of presheaves of modules
  `ψ : K ⟶ A.val` into a sheaf of modules through which every morphism to a sheaf of modules
  factors uniquely is locally injective.
* `DCAG.SheafOfModules.exists_locallyBijective_pairing`: an invertible sheaf of modules admits a
  locally bijective pairing `L.val ⊗ Np ⟶ O` of presheaves of modules.
* `DCAG.SheafOfModules.exists_fin_tmul_eq`: every element of a tensor product of modules is a
  sum of finitely many pure tensors, indexed by `Fin n`.

## Implementation notes

Invertibility is `DCAG.SheafOfModules.IsInvertible` (Tag 01CS): tensoring by `L` is an
equivalence, where the tensor functor is pinned down by the universal property of the associated
sheaf of the pointwise presheaf tensor product. From it one extracts a module `Np` and a pairing
`ψ : L.val ⊗ Np ⟶ O` of *presheaves* of modules which is universal among maps into sheaves of
modules. Local surjectivity of `ψ` holds on any site whatsoever
(`isLocallySurjective_of_universal`); local injectivity does not, and this is the one place
sheafification is used: `isLocallyInjective_of_universal` compares `ψ` with the sheafification
unit `K ⟶ K^#`, which exists by `HasWeakSheafify J AddCommGrpCat` and is locally injective by
`J.WEqualsLocallyBijective AddCommGrpCat`. Local injectivity of `ψ` is exactly what is needed to
factor the projection `L ⊗ N ⟶ L` of Stacks' proof through `ψ`, i.e. to read that projection on
the *sheaf* tensor product rather than on the presheaf one. These hypotheses are assumed by the
Stacks statement itself, whose part (2) names the sheaf tensor product `L ⊗_O N ≅ O`. Nothing
here uses that `SheafOfModules O` is abelian, so `HasWeakSheafify` suffices in place of
`HasSheafify` and no `HasSheafCompose` instance is required.

Because the conclusion is a statement about the slice sites `C/V i`, the same universal property
is needed there, which is why `(J.over V).WEqualsLocallyBijective AddCommGrpCat` is assumed for
every `V`. No slice-site sheafification functor is needed, only the identification of the class
it inverts.

The comparison between the restriction of `Lp ⊗ Np` to a slice site and the tensor product of
the restrictions is not proved by hand: restriction is spelled as
`PresheafOfModules.pushforward₀OfCommRingCat`, which Mathlib equips with a `Functor.Monoidal`
instance, and `slicePairing` is built from its `μIso` and `εIso`. Both of these are componentwise
the identity (`slicePairing_app` is `rfl`), while asking for the functor-level equality of the two
tensor products directly exceeds the heartbeat limit. The underlying presheaf of
`(L.over V).val` is definitionally `(sliceFunctor V).obj L.val`, so the conclusion is stated with
Mathlib's `SheafOfModules.over` and `Sheaf.over` with no transport.

Local bijectivity transfers to a slice site because `Over.forget V` is cocontinuous for
`J.over V` and `J` (`Presheaf.isLocallySurjective_whisker` and its injective counterpart); on
underlying presheaves the pushforward of a morphism is literally the whiskering by
`(Over.forget V).op`.

The covering family is produced from the image sieve of `ψ` at the unit section `1`: its index
type is `Σ V : C, {g : V ⟶ U // S.arrows g}`, which lives in `Type (max u v)`, and the sieve it
generates contains `S`, hence is covering. On each member, the local preimage of `1` is an element
of a presheaf tensor product, hence a finite sum `∑ x j ⊗ₜ y j` of pure tensors with
`ψ (∑ x j ⊗ₜ y j) = 1`, which is the dual basis fed to `isSplitMono_of_dualBasis`.

Universes are those of the Stacks Tag 05NA formalization: the site objects and morphisms live
in independent universes `u` and `v`, while the ring and module sections share a universe `w`, as
Mathlib's monoidal structure on presheaves of modules requires. Nothing relates `w` to the size of
the site.

## References

* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory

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
    (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O)}

/-- An invertible sheaf of modules admits a locally bijective pairing with some presheaf of
modules. -/
theorem exists_locallyBijective_pairing
    {Lp : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
      O)}
    (hLp : Presheaf.IsSheaf J Lp.presheaf)
    (hL : IsInvertible O hO (⟨Lp, hLp⟩ : SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))) :
    ∃ (Np : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
      O))
      (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
        (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))),
      PresheafOfModules.IsLocallySurjective J ψ ∧
        PresheafOfModules.IsLocallyInjective J ψ := by
  obtain ⟨F, hF, ⟨a⟩⟩ := hL.exists_tensorFunctor
  have := hF
  set N := F.objPreimage (SheafOfModules.unit
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) with hN
  set e := F.objObjPreimageIso (SheafOfModules.unit
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) with he
  have huniv : ∀ S : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
    hO),
      Function.Bijective fun g : SheafOfModules.unit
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
        = (fun f : F.obj N ⟶ S =>
            a.ι.app N ≫ (SheafOfModules.forget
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

lemma isLocallySurjective_sliceFunctor_map (V : C)
    {Lp Np : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
      O)} (ψ : Lp ⟶ Np)
    [PresheafOfModules.IsLocallySurjective J ψ] :
    PresheafOfModules.IsLocallySurjective (J.over V) ((sliceFunctor (O := O) V).map ψ) :=
  Presheaf.isLocallySurjective_whisker (J.over V) J (Over.forget V)
    ((PresheafOfModules.toPresheaf _).map ψ)

lemma isLocallyInjective_sliceFunctor_map (V : C)
    {Lp Np : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
      O)} (ψ : Lp ⟶ Np)
    [PresheafOfModules.IsLocallyInjective J ψ] :
    PresheafOfModules.IsLocallyInjective (J.over V) ((sliceFunctor (O := O) V).map ψ) :=
  Presheaf.isLocallyInjective_whisker (J.over V) J (Over.forget V)
    ((PresheafOfModules.toPresheaf _).map ψ)

/-- The restriction of a pairing `Lp ⊗ Np ⟶ O` to a slice site. -/
noncomputable def slicePairing (V : C)
    {Lp Np : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
      O)}
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O))) :
    (sliceFunctor (O := O) V).obj Lp ⊗ (sliceFunctor (O := O) V).obj Np ⟶
      𝟙_ (PresheafOfModules.{w}
        (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf ((Over.forget V).op ⋙ O)))
          :=
  (Functor.Monoidal.μIso (sliceFunctor (O := O) V) Lp Np).hom ≫
    (sliceFunctor (O := O) V).map ψ ≫ (Functor.Monoidal.εIso (sliceFunctor (O := O) V)).inv

instance isLocallySurjective_slicePairing (V : C)
    {Lp Np : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
      O)}
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O)))
    [PresheafOfModules.IsLocallySurjective J ψ] :
    PresheafOfModules.IsLocallySurjective (J.over V) (slicePairing V ψ) := by
  have h := isLocallySurjective_sliceFunctor_map (J := J) (O := O) V ψ
  dsimp only [slicePairing, PresheafOfModules.IsLocallySurjective]
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

instance isLocallyInjective_slicePairing (V : C)
    {Lp Np : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
      O)}
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf O)))
    [PresheafOfModules.IsLocallyInjective J ψ] :
    PresheafOfModules.IsLocallyInjective (J.over V) (slicePairing V ψ) := by
  have h := isLocallyInjective_sliceFunctor_map (J := J) (O := O) V ψ
  dsimp only [slicePairing, PresheafOfModules.IsLocallyInjective]
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- A section over `V` of a presheaf of modules is a global section of its restriction to the
slice site over `V`. -/
noncomputable def sliceSection (V : C)
    {Lp : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
      O)} (a : Lp.obj (op V)) :
    ((sliceFunctor (O := O) V).obj Lp).sections :=
  PresheafOfModules.sectionsMk (fun W => Lp.map (W.unop.hom).op a) (fun {W W'} f => by
    change Lp.map (f.unop.left).op (Lp.map (W.unop.hom).op a) = Lp.map (W'.unop.hom).op a
    rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w f.unop])

@[simp]
lemma sliceSection_eval (V : C)
    {Lp : PresheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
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
  rfl

end Main

end DCAG.SheafOfModules

end
