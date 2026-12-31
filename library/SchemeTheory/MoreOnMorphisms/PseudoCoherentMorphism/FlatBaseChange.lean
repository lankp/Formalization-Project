/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentMorphism/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.Flat
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TowerModule
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Flat base change of a pseudo-coherent morphism

## Main results

* `Algebra.PseudoCoherent.of_isPushout_of_flat`: a flat base change of a pseudo-coherent ring map is
  pseudo-coherent.
* `AlgebraicGeometry.pseudoCoherent_of_isPullback_of_flat`: a flat base change of a pseudo-coherent
  morphism of schemes is pseudo-coherent.

## References

* [Stacks Project, Tag 0680](https://stacks.math.columbia.edu/tag/0680)
* [Stacks Project, Tag 067A](https://stacks.math.columbia.edu/tag/067A)
* [Stacks Project, Tag 00M3](https://stacks.math.columbia.edu/tag/00M3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry TensorProduct
open CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence

universe u v

namespace RingHom

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A flat `R`-algebra is Tor independent from each `R`-algebra.  See also [SGA 7, VIII 1.2]. -/
private lemma torIndependent_of_flat_right {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Module.Flat R B] :
    TorIndependent R A B := by
  rw [torIndependent_iff_isZero_tor]
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by lia⟩
  obtain ⟨e⟩ := nonempty_tor_iso_flip R (k + 1)
  refine IsZero.of_iso (isZero_Tor_succ_of_flat (ModuleCat.of R B) (ModuleCat.of R A) k) ?_
  simpa [Functor.flip] using (e.app (ModuleCat.of R A)).app (ModuleCat.of R B)

/-- The derived extension of scalars along a flat ring map `S → B` maps `S` to `B`. -/
private def derivedExtensionScalarsRingSingleIsoOfFlat {S B : Type u} [CommRing S] [CommRing B]
    (f : S →+* B) (hf : f.Flat) :
    (derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B) := by
  let F := ModuleCat.extendScalars.{u, u, u} f
  letI : Algebra S B := f.toAlgebra
  have : Module.Flat S B := hf
  have : F.Additive :=
    ⟨fun {_ _ g h} ↦ ModuleCat.hom_ext <|
      LinearMap.baseChange_add (A := B) (f := g.hom) (g := h.hom)⟩
  have hexact : ∀ T : ShortComplex (ModuleCat.{u} S), T.Exact → (T.map F).Exact := by
    intro T hT
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢
    exact Module.Flat.lTensor_exact B hT
  have hlimits := ((Functor.exact_tfae F).out 2 4).mp hexact
  have : PreservesFiniteLimits F := hlimits.1
  have : PreservesFiniteColimits F := hlimits.2
  exact (PseudoCoherence.derivedExtensionIsoOfExact f).app _ ≪≫
    (F.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).mapIso (RingHom.extendScalarsRingIso f)

/-- For `B` pseudo-coherent and `A'` flat over `A`, the `A'`-algebra `A' ⊗[A] B` is pseudo-coherent.
See also [SGA 6, III 1.10], [SGA 6, III 4.7]. -/
@[sga "6 III 1.1.3" "Clause (ii)"]
private theorem _root_.Algebra.PseudoCoherent.baseChange_of_flat
    {A B A' : Type u} [CommRing A] [CommRing B] [CommRing A']
    [Algebra A B] [Algebra A A'] [Module.Flat A A']
    [h : Algebra.PseudoCoherent A B] :
    letI : Algebra A' (A' ⊗[A] B) := Algebra.TensorProduct.leftAlgebra
    Algebra.PseudoCoherent A' (A' ⊗[A] B) := by
  let : Algebra A' (A' ⊗[A] B) := Algebra.TensorProduct.leftAlgebra
  obtain ⟨_, hrel⟩ := Algebra.pseudoCoherent_iff_exists_isModuleRelativelyPseudoCoherent.mp h
  have hfFlat : (Algebra.TensorProduct.includeRight.toRingHom : B →+* A' ⊗[A] B).Flat :=
    flat_algebraMap_iff.mpr <| Module.Flat.isBaseChange A B A' (A' ⊗[A] B)
      (Algebra.IsPushout.out (R := A) (S := B) (R' := A') (S' := A' ⊗[A] B))
  have hmain :=
    PseudoCoherence.derivedExtensionScalars_preserves_relativelyPseudoCoherent_of_torIndependent
      (R := A) (A := B) (R' := A')
      ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B))
      (torIndependent_of_flat_right (R := A) (A := B) (B := A'))
  dsimp only at hmain
  exact Algebra.pseudoCoherent_iff_isModuleRelativelyPseudoCoherent.mpr fun m ↦
    PseudoCoherence.IsRelativelyPseudoCoherentFrom.of_iso
      (derivedExtensionScalarsRingSingleIsoOfFlat _ hfFlat) m
      (hmain.2 hrel m)

/-- Let `A → B` be pseudo-coherent, `A → A'` flat, and `B'` the pushout `A' ⊗_A B`.  Then `A' → B'`
is pseudo-coherent. -/
theorem _root_.Algebra.PseudoCoherent.of_isPushout_of_flat
    (A B : Type u) {A' : Type u} {B' : Type v} [CommRing A] [CommRing B] [CommRing A']
    [CommRing B'] [Algebra A B] [Algebra A A'] [Algebra A B'] [Algebra B B'] [Algebra A' B']
    [IsScalarTower A B B'] [IsScalarTower A A' B']
    [Algebra.IsPushout A A' B B'] [Module.Flat A A']
    [Algebra.PseudoCoherent A B] :
    Algebra.PseudoCoherent A' B' :=
  (Algebra.PseudoCoherent.baseChange_of_flat (A := A) (B := B) (A' := A')).equiv
    (Algebra.IsPushout.equiv A A' B B')

end RingHom

namespace AlgebraicGeometry

/-- In a cartesian square on `f` pseudo-coherent and `g` flat, let `U ⊆ f⁻¹ V` and `V' ⊆ g⁻¹ V` be
affine opens.  Then the map of sections from `V'` to `g'⁻¹ U ∩ f'⁻¹ V'` is pseudo-coherent. -/
private theorem pseudoCoherent_appLE_of_isPullback_of_flat {X X' S S' : Scheme.{u}} {f : X ⟶ S}
    {g : S' ⟶ S} {g' : X' ⟶ X} {f' : X' ⟶ S'} (sq : IsPullback g' f' f g) [Flat g]
    [PseudoCoherent f] {V : S.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V) {V' : S'.Opens} (hV' : IsAffineOpen V') (hV'V : V' ≤ g ⁻¹ᵁ V) :
    (f'.appLE V' (g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') inf_le_right).hom.PseudoCoherent := by
  have hsq := isPushout_appLE_of_isPullback sq hV hU hUV hV' hV'V rfl
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  let : Algebra Γ(S, V) Γ(S', V') := (g.appLE V V' hV'V).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(X', g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') :=
    (g'.appLE U _ inf_le_left).hom.toAlgebra
  let : Algebra Γ(S', V') Γ(X', g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') :=
    (f'.appLE V' _ inf_le_right).hom.toAlgebra
  let : Algebra Γ(S, V) Γ(X', g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') :=
    ((g'.appLE U _ inf_le_left).hom.comp (f.appLE V U hUV).hom).toAlgebra
  have : IsScalarTower Γ(S, V) Γ(X, U) Γ(X', g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(S, V) Γ(S', V') Γ(X', g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V') :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hsq.w)
  have := algebra_isPushout_appLE_of_isPullback sq hV hU hUV hV' hV'V rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have : Module.Flat Γ(S, V) Γ(S', V') :=
    HasRingHomProperty.appLE @Flat g ‹Flat g› ⟨V, hV⟩ ⟨V', hV'⟩ hV'V
  exact (HasRingHomProperty.appLE @PseudoCoherent f ‹PseudoCoherent f› ⟨V, hV⟩ ⟨U, hU⟩
    hUV).of_isPushout_of_flat

/-- A flat base change of a pseudo-coherent morphism of schemes is pseudo-coherent. -/
@[stacks 0680]
theorem pseudoCoherent_of_isPullback_of_flat {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} (sq : IsPullback g' f' f g) [Flat g] [PseudoCoherent f] :
    PseudoCoherent f' := by
  refine (HasRingHomProperty.iff_exists_appLE (P := @PseudoCoherent)
    RingHom.pseudoCoherent_stableUnderCompositionWithLocalizationAway.left).mpr fun x ↦ ?_
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f.base (g'.base x) ∈ (⊤ : S.Opens) from trivial)
  have hbase : g.base (f'.base x) = f.base (g'.base x) :=
    (congrArg (fun q : X' ⟶ S ↦ q.base x) sq.w).symm
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (show g'.base x ∈ f ⁻¹ᵁ V from hxV)
  obtain ⟨V', hV', hxV', hV'V⟩ := exists_isAffineOpen_mem_and_subset
    (show f'.base x ∈ g ⁻¹ᵁ V by simpa [hbase] using hxV)
  exact ⟨⟨V', hV'⟩, ⟨g' ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ V',
      IsAffineOpen.inf_preimage_of_isPullback sq hV hU hUV hV' hV'V rfl⟩,
    ⟨hxU, hxV'⟩, inf_le_right, pseudoCoherent_appLE_of_isPullback_of_flat sq hV hU hUV hV' hV'V⟩

/-- For `f` pseudo-coherent and `g` flat, the projection of `X ×_S S'` to `S'` is pseudo-coherent.
-/
theorem pseudoCoherent_pullback_snd {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) [Flat g]
    [PseudoCoherent f] : PseudoCoherent (Limits.pullback.snd f g) :=
  pseudoCoherent_of_isPullback_of_flat (IsPullback.of_hasPullback f g)

end AlgebraicGeometry
