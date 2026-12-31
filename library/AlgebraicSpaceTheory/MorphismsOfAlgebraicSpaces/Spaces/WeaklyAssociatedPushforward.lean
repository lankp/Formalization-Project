/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat

/-!
# Modules and surjective étale charts

Pullback of modules along a surjective étale morphism from a scheme is faithful. A morphism of
affine schemes is an affine morphism of algebraic spaces.

## References

* [Stacks Project, Tag 0CUQ](https://stacks.math.columbia.edu/tag/0CUQ)
* [Stacks Project, Tag 0CU2](https://stacks.math.columbia.edu/tag/0CU2)
* [Stacks Project, Tag 0CUU](https://stacks.math.columbia.edu/tag/0CUU)
* [Stacks Project, Tag 0CTZ](https://stacks.math.columbia.edu/tag/0CTZ)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Pullback along a surjective étale morphism -/

/-- Let `W ⟶ V` be a surjective morphism of étale charts of `X`, and let `G` be an `𝒪_X`-module. The
restriction `G(V) ⟶ G(W)` is injective. -/
theorem injective_val_map_of_etale_surjective (X : AlgebraicSpaces B S hS)
    (G : Modules.{u, m} B S hS X.1 X.2) {V W : SmallEtale B S hS X.1} (k : W ⟶ V)
    (hk : Etale ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).map k))
    (hs : Surjective ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).map k)) :
    Function.Injective (G.val.map k.op) := by
  have hpre : Presieve.singleton k ∈ SmallEtale.precoverage B S hS X.1 V := by
    rw [SmallEtale.precoverage_eq_comap, Precoverage.mem_comap_iff, Presieve.map_singleton]
    exact B.singleton_mem_etalePrecoverage _ hs hk
  have hcov : Sieve.generate (Presieve.singleton k) ∈ SmallEtale.topology B S hS X.1 V :=
    Precoverage.generate_mem_toGrothendieck hpre
  intro x y h
  refine G.isSheaf.isSeparated V _ hcov x y ?_
  rintro Z f hf
  obtain ⟨T, c, d, hd, rfl⟩ := hf
  cases hd
  have h2 : G.val.presheaf.map k.op x = G.val.presheaf.map k.op y := h
  have hmap : G.val.presheaf.map (c ≫ k).op
      = G.val.presheaf.map k.op ≫ G.val.presheaf.map c.op :=
    G.val.presheaf.map_comp k.op c.op
  have e : ∀ z, G.val.presheaf.map (c ≫ k).op z
      = G.val.presheaf.map c.op (G.val.presheaf.map k.op z) := fun z ↦
    (ConcreteCategory.congr_hom hmap z).trans (CategoryTheory.comp_apply _ _ z)
  exact (e x).trans
    ((congrArg (fun z ↦ G.val.presheaf.map c.op z) h2).trans (e y).symm)

/-- Restriction of modules along a surjective étale morphism from a scheme is faithful. -/
theorem faithful_etaleModulePullback {X : AlgebraicSpaces B S hS}
    (U : BigFppfOver B S hS) (i : schemeSpace U ⟶ X) (hi : IsEtale B S hS i.hom)
    (hs : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf i.hom) :
    (etaleModulePullback.{u, m} B S hS i hi).Faithful := by
  let T := BigFppfOver.toScheme B S hS
  let P := MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u}) T
  have hi' : P.presheaf i.hom := (isEtale_iff_presheaf_of_yoneda B S hS i.hom).1 hi
  constructor
  intro F G a b hab
  ext V s
  let r := hs.rep
  let p := r.fst' V.unop.1.hom
  let q := r.snd V.unop.1.hom
  have sq := r.isPullback' V.unop.1.hom
  have hp : P p := V.unop.2.property i.hom (yoneda.map q) p sq.flip
  have hq : Etale (T.map q) := hi'.property V.unop.1.hom (yoneda.map p) q sq
  have hqs : Surjective (T.map q) := hs.property V.unop.1.hom (yoneda.map p) q sq
  let W : SmallEtale B S hS (schemeSpace U).1 :=
    ⟨CostructuredArrow.mk (yoneda.map p), (presheaf_yoneda_map_etale_iff B S hS p).2 hp⟩
  let L := smallEtalePostcomp B S hS i hi
  let k : L.obj W ⟶ V.unop := ⟨CostructuredArrow.homMk q sq.w.symm⟩
  apply injective_val_map_of_etale_surjective B S hS X G k hq hqs
  refine (PresheafOfModules.naturality_apply a.val k.op s).symm.trans
    (Eq.trans ?_ (PresheafOfModules.naturality_apply b.val k.op s))
  exact congrArg (fun t ↦ t.val.app (.op W) (F.val.map k.op s)) hab

/-- Pullback of modules along a surjective étale morphism from a scheme is faithful. -/
theorem faithful_modulePullback {X : AlgebraicSpaces B S hS}
    (U : BigFppfOver B S hS) (i : schemeSpace U ⟶ X) (hi : IsEtale B S hS i.hom)
    (hs : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf i.hom) :
    (modulePullback B S hS i).Faithful :=
  have := faithful_etaleModulePullback.{u, u} B S hS U i hi hs
  Functor.Faithful.of_iso (modulePullbackIsoEtaleModulePullback B S hS i hi).symm

/-! ### Morphisms of affine schemes -/

/-- A morphism of affine schemes is an affine morphism of algebraic spaces. -/
theorem isAffineHom_yoneda_map {U V : BigFppfOver B S hS} (f : U ⟶ V)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] :
    IsAffineHom B S hS (yoneda.map f) := by
  let T := BigFppfOver.toScheme B S hS
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  intro Z g
  obtain ⟨g', rfl⟩ : ∃ g' : Z.1 ⟶ V, yoneda.map g' = g := ⟨_, yoneda.map_preimage g⟩
  have hZ : IsAffine (T.obj Z.1) := Z.2
  have hW : IsAffineOver B S hS (pullback f g') :=
    IsAffine.of_isIso (PreservesPullback.iso T f g').hom
  exact ⟨⟨pullback f g', hW⟩, yoneda.map (pullback.fst f g'), pullback.snd f g',
    (IsPullback.of_hasPullback f g').map yoneda⟩

end AlgebraicGeometry.Space

end
