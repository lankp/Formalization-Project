/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Slice/FlatLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatnessAndRightExactness
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
public import Preliminaries.CohomologyOnSites.Slice.Sheafification
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.ModulesOnSites.QcohRestrictEquiv.IsoLocality
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# Flatness of a sheaf of modules is local on the site

Let `(C, O)` be a ringed site, `M` a sheaf of `O`-modules and `V : ι → C` a family of objects that
covers the final object. If the restriction of `M` to every `V i` is flat, then `M` is flat.

## Main results

* `DCAG.SheafOfModules.mono_of_mono_over`: monomorphisms of sheaves of modules are local on the
  site.
* `DCAG.SheafOfModules.isFlat_of_coversTop`: flatness is local on the site.

## References

* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

namespace DCAG.SheafOfModules

/-- Let `f` and `m` form a commutative square with two isomorphisms. If `m` is a monomorphism, then
so is `f`. -/
private theorem mono_of_mono_sq {D : Type*} [Category* D] {A B A' B' : D}
    (f : A ⟶ B) {eA : A ≅ A'} {eB : B ≅ B'} {m : A' ⟶ B'}
    (h : f ≫ eB.hom = eA.hom ≫ m) (hm : Mono m) : Mono f :=
  have := hm
  mono_of_mono_fac h

section MonoLocality

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : C, HasSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Let `V : ι → C` be a family of objects that covers the final object of the site. If the
restriction of a morphism `φ` of sheaves of modules to every `V i` is a monomorphism, then so is
`φ`. -/
theorem mono_of_mono_over {ι : Type*} {V : ι → C} (hV : J.CoversTop V)
    {M N : _root_.SheafOfModules.{w} R} (φ : M ⟶ N)
    (h : ∀ i, Mono (φ.over (V i))) : Mono φ := by
  rw [Preadditive.mono_iff_isZero_kernel]
  have hover : ∀ i, IsZero ((kernel φ).over (V i)) := by
    intro i
    have := h i
    have : PreservesFiniteLimits (_root_.SheafOfModules.overFunctor.{w} R (V i)) :=
      LocalCokernel.overFunctor_preservesFiniteLimits (V i)
    exact IsZero.of_iso (IsZero.of_iso (isZero_zero _) (kernel.ofMono (φ.over (V i))))
      (PreservesKernel.iso (_root_.SheafOfModules.overFunctor R (V i)) φ)
  have hiso : IsIso (0 : kernel φ ⟶ kernel φ) := by
    refine DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_over hV _ fun i ↦ ?_
    have hz : (0 : kernel φ ⟶ kernel φ).over (V i) = 0 := Functor.map_zero _ _ _
    rw [hz, (hover i).eq_of_src 0 (𝟙 _)]
    infer_instance
  rw [IsZero.iff_id_eq_zero]
  exact (IsIso.hom_inv_id (0 : kernel φ ⟶ kernel φ)).symm.trans zero_comp

end MonoLocality

section Flat

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Let the restriction of `M` to `V` be flat and `g` a monomorphism of sheaves of modules. Then the
restriction to `V` of the tensor product of `g` with `M` is a monomorphism. -/
private lemma mono_sheafTensor_map_app_over (V : X.C) (M : RingedSite.Modules.{u, v, w} X)
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{v, max u v, w, w}
      (O := (X.over V).O) (M.over V))
    {A B : RingedSite.Modules.{u, v, w} X} (g : A ⟶ B) [Mono g] :
    Mono ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).map g).app M).over V) := by
  let T := (DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, w, w}
    (X.O.over V)).flip.obj (M.over V)
  have hmg : Mono (g.over V) :=
    have := preservesHomology_overFunctor (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) V
    inferInstance
  have hF := exactFunctor_sheafTensorFlip_of_isFlat (X.O.over V) (M.over V) hM
  rw [exactFunctor_iff] at hF
  obtain ⟨_, _⟩ := hF
  have : T.Additive := Functor.additive_of_preserves_binary_products _
  exact mono_of_mono_sq _ (RingedSite.sheafTensorOverIso_naturality_left X V g M)
    (@Functor.map_mono _ _ _ _ T inferInstance _ _ (g.over V) hmg)

/-- Let `V : ι → C` be a family of objects that covers the final object of the site. If the
restriction of a sheaf of modules `M` to every `V i` is flat, then `M` is flat. -/
theorem isFlat_of_coversTop {ι : Type*} {V : ι → X.C} (hV : X.J.CoversTop V)
    (M : RingedSite.Modules.{u, v, w} X)
    (hM : ∀ i, AlgebraicGeometry.SheafOfModules.IsFlat.{v, max u v, w, w}
      (O := (X.over (V i)).O) (M.over (V i))) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) M := by
  refine isFlat_of_exactFunctor_sheafTensorFlip X.O M ?_
  let T := DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O
  have : PreservesFiniteColimits (T.flip.obj M) :=
    preservesFiniteColimits_sheafTensorFlipObj X.O M
  have : (T.flip.obj M).Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (T.flip.obj M)
    Functor.additive_of_preservesBinaryBiproducts _
  have : (T.flip.obj M).PreservesMonomorphisms :=
    ⟨fun {A B} g (hg : Mono g) ↦ mono_of_mono_over hV _
      fun i ↦ mono_sheafTensor_map_app_over (V i) M (hM i) g⟩
  exact DCAG.Sites.AbelianLowerShriek.exactFunctor_of_preservesMonomorphisms _

end Flat

end DCAG.SheafOfModules

end
