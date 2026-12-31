/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Lifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Lifting a complex across a quotient

Let `I` be an ideal of a commutative ring `R`. Reduction modulo `I` is realized here as extension
of scalars along `R → R ⧸ I`, and its derived version as the total left derived functor of that
extension, namely the canonical datum
`CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars` of [stacks 064H]. This
module reverses that passage: a bounded above complex of `R ⧸ I`-modules representing the derived
reduction of an object `K` of `D(R)` is, under suitable hypotheses on its terms, the reduction of
a bounded above complex of `R`-modules representing `K` itself.

The result is proved for an abstract class `P` of projective `R`-modules which is closed under
finite direct sums and complementary summands and which detects surjectivity modulo `I`.
Instantiating `P` at finite stably free modules, at finite projective modules over a henselian
pair, or at projective modules over a nilpotent quotient yields the corresponding lifting
theorems; the finite stably free instance is carried out here.

## Main results

* `DCAG.Perfect.exists_boundedAbove_lift_representing_of_datum`: its general form, stated
  for an arbitrary total derived extension-of-scalars datum rather than the canonical one.
* `DCAG.Perfect.exists_boundedAbove_lift_representing_iso`: the refinement in which a
  *prescribed* derived identification of the given complex with the reduction of `K` is lifted
  together with the complex, so that the comparison square commutes on the nose. This is the form
  the consumers of the theorem need, since they have to propagate a chosen identification through
  an induction.

## Implementation notes

The quotient `P / IP` is expressed as extension of scalars from `R` to `R ⧸ I`. Thus the given
complex and the reduction of a lifted complex are complexes of actual `R ⧸ I`-modules, and an
identification between them is an isomorphism of complexes, hence compatible with every
differential. Representation of an object of a derived category by a complex is an isomorphism
from the image of the complex under the localization functor, and the conclusions are existential
rather than data-valued: the lifted complex is not canonical.

The source statements are about *the* derived reduction, so the tagged results are stated for the
canonical datum. Only the comparison natural transformation carried by that datum enters the
proofs, however, so each is factored through a general form quantifying over an arbitrary total
derived extension-of-scalars datum, which is therefore applicable to any construction of
`- ⊗ᴸ_R R/I`. These general forms, and the refinements which lift a prescribed derived
identification, carry the datum as an explicit argument and are untagged.

The lift is built as a shift of the cokernel of a map into an acyclic lift of a mapping cone. The
acyclic lift is `LiftAcyclic.exists_lift_acyclic_complex`, used at the same module universe as the
given complex; the mapping cone is the cone on the quasi-isomorphism which realizes the prescribed
derived identification, available because a bounded above complex whose terms are reductions of
projectives is K-projective.

Ring and module universes are kept independent: `R : Type u` and modules in `ModuleCat.{max v u}`.

Stable freeness is Mathlib's `Module.IsStablyFree`: the existence of a finite free complement
making a direct sum free. Together with `Module.Finite` this is the Stacks Project's class of
finite stably free modules, and the two-out-of-three property those modules enjoy is proved here
directly in that formulation, the ambient module being finite so that both complements of a
splitting are again finite free.

## References

* [Stacks Project, Tag 0BCA](https://stacks.math.columbia.edu/tag/0BCA)
* [Stacks Project, Tag 0BCB](https://stacks.math.columbia.edu/tag/0BCB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

open scoped TensorProduct ZeroObject

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

section BoundedAboveLift

/-- A bounded above complex of `R ⧸ I`-modules whose terms are reductions of projective
`R`-modules is K-projective. -/
private theorem isKProjective_of_reduction_terms
    {R : Type u} [CommRing R] (I : Ideal R)
    (P : ModuleCat.{max v u} R → Prop)
    (E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ)
    (hprojective : ∀ M, P M → Module.Projective R M)
    (hbdd : ∃ b, E.IsStrictlyLE b)
    (hterms : ∀ i, ∃ M, P M ∧ Nonempty
      (E.X i ≅
        (ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)).obj M)) :
    E.IsKProjective := by
  obtain ⟨b, hb⟩ := hbdd
  have : E.IsStrictlyLE b := hb
  have htermProjective (i : ℤ) : Projective (E.X i) := by
    obtain ⟨M, hM, ⟨e⟩⟩ := hterms i
    have : Module.Projective R M := hprojective M hM
    have : Projective M := inferInstance
    have hFM : Projective
        ((ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)).obj M) :=
      (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).map_projective M inferInstance
    exact Projective.of_iso e.symm hFM
  exact CochainComplex.isKProjective_of_projective E b

/-- An isomorphism in the derived category out of a K-projective complex is realized by an
honest quasi-isomorphism of complexes. -/
@[sga "6 II 1.2" "1.2 d), special case"]
private theorem exists_quasiIso_of_derived_iso
    {A : Type*} [Category A] [Abelian A]
    [HasDerivedCategory A]
    (E L : CochainComplex A ℤ) [E.IsKProjective]
    (e : (DerivedCategory.Q).obj E ≅ (DerivedCategory.Q).obj L) :
    ∃ δ : E ⟶ L, QuasiIso δ ∧ (DerivedCategory.Q).map δ = e.hom := by
  obtain ⟨β, hβ⟩ := (CochainComplex.IsKProjective.Qh_map_bijective E
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L)).surjective
    ((DerivedCategory.quotientCompQhIso A).hom.app E ≫ e.hom ≫
      (DerivedCategory.quotientCompQhIso A).inv.app L)
  obtain ⟨δ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective β
  have h := DerivedCategory.quotientCompQhIso_hom_naturality (C := A) δ
  rw [hβ] at h
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at h
  have hQ : (DerivedCategory.Q).map δ = e.hom :=
    ((cancel_epi ((DerivedCategory.quotientCompQhIso A).hom.app E)).1 h).symm
  refine ⟨δ, ?_, hQ⟩
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, hQ]
  infer_instance

/-- The restriction of the extension of scalars of `M` along `R → R ⧸ I` is `M / IM`. -/
private noncomputable abbrev reductionRestrictIso
    {R : Type u} [CommRing R] (I : Ideal R) (M : ModuleCat.{max v u} R) :
    (ModuleCat.restrictScalars.{max v u} (Ideal.Quotient.mk I)).obj
        ((ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)).obj M) ≅
      ModuleCat.of R (M ⧸ (I • (⊤ : Submodule R M))) :=
  LinearEquiv.toModuleIso (TensorProduct.quotTensorEquivQuotSMul M I)

/-- A map between modules in a class of projectives detecting surjectivity through `F` is an
isomorphism as soon as its image under `F` is. -/
private theorem isIso_of_isIso_map
    {R S : Type*} [Ring R] [Ring S]
    (F : ModuleCat R ⥤ ModuleCat S) (P : ModuleCat R → Prop)
    (hprojective : ∀ M, P M → Module.Projective R M)
    (hsurjective : ∀ (M N : ModuleCat R) (f : M ⟶ N), P M → P N →
      Function.Surjective (F.map f).hom → Function.Surjective f.hom)
    {M N : ModuleCat R} (hM : P M) (hN : P N) (f : M ⟶ N)
    [IsIso (F.map f)] : IsIso f := by
  have hfSurj : Function.Surjective f.hom := hsurjective M N f hM hN
    ((ModuleCat.epi_iff_surjective (F.map f)).1 inferInstance)
  have : Epi f := (ModuleCat.epi_iff_surjective f).2 hfSurj
  have : Module.Projective R N := hprojective N hN
  have : Projective N := inferInstance
  let s : N ⟶ M := Projective.factorThru (𝟙 N) f
  have hs : s ≫ f = 𝟙 N := Projective.factorThru_comp (𝟙 N) f
  have hFs : F.map s ≫ F.map f = 𝟙 _ := by
    simp only [← F.map_comp, hs, F.map_id]
  have hFf : F.map f ≫ F.map s = 𝟙 _ := by
    rw [IsIso.eq_inv_of_inv_hom_id hFs]
    exact IsIso.hom_inv_id _
  have hFfs : F.map (f ≫ s) = 𝟙 _ := by
    simpa only [F.map_comp] using hFf
  have hfsSurj : Function.Surjective (F.map (f ≫ s)).hom := by
    rw [hFfs]
    exact fun y => ⟨y, rfl⟩
  have : Epi (f ≫ s) := (ModuleCat.epi_iff_surjective (f ≫ s)).2
    (hsurjective M M (f ≫ s) hM hM hfsSurj)
  have hfs : f ≫ s = 𝟙 M := (cancel_epi (f ≫ s)).mp (by simp [reassoc_of% hs])
  exact ⟨⟨s, hfs, hs⟩⟩

/-- The unit `M ⟶ M / IM` of the extension-restriction adjunction is an epimorphism. -/
private theorem reductionUnit_epi
    {R : Type u} [CommRing R] (I : Ideal R) (M : ModuleCat.{max v u} R) :
    Epi ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit.app M) := by
  let e := reductionRestrictIso I M
  have h : (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit.app M ≫ e.hom =
      ModuleCat.ofHom (Submodule.mkQ (I • (⊤ : Submodule R M))) := by
    ext x
    change TensorProduct.quotTensorEquivQuotSMul M I ((1 : R ⧸ I) ⊗ₜ[R] x) = _
    simp
  have : Epi ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit.app M ≫ e.hom) := by
    rw [h]
    exact (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  exact (epi_comp_iff_of_isIso _ e.hom).1 inferInstance

/-- A map between the reductions of modules lifts to a map of modules as soon as the source is
projective. -/
private theorem exists_reduction_map
    {R : Type u} [CommRing R] (I : Ideal R)
    {M N : ModuleCat.{max v u} R} [Projective M]
    (f : (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj M ⟶
      (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj N) :
    ∃ g : M ⟶ N, (ModuleCat.extendScalars (Ideal.Quotient.mk I)).map g = f := by
  let adj := ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)
  have := reductionUnit_epi I N
  let g := Projective.factorThru (adj.homEquiv _ _ f) (adj.unit.app N)
  refine ⟨g, adj.homEquiv _ _ |>.injective ?_⟩
  rw [adj.homEquiv_unit]
  exact (adj.unit.naturality g).symm.trans (Projective.factorThru_comp _ _)

/-- Extension of scalars along `R → R ⧸ I` preserves binary biproducts. -/
private noncomputable instance reduction_preservesBinaryBiproducts
    {R : Type u} [CommRing R] (I : Ideal R) :
    PreservesBinaryBiproducts
      (ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)) :=
  preservesBinaryBiproducts_of_preservesBinaryCoproducts _

/-- Extension of scalars along `R → R ⧸ I` is additive. -/
private noncomputable instance reduction_additive
    {R : Type u} [CommRing R] (I : Ideal R) :
    (ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _

/-- A splitting of the reduction of `f` off a reduced summand lifts to a splitting of `f`
itself. -/
private theorem exists_biprod_iso_of_reduction
    {R : Type u} [CommRing R] (I : Ideal R)
    (P : ModuleCat.{max v u} R → Prop)
    (hp : ∀ M, P M → Module.Projective R M)
    (hsum : ∀ M N, P M → P N → P (M ⊞ N))
    (hs : ∀ (M N : ModuleCat.{max v u} R) (f : M ⟶ N), P M → P N →
      Function.Surjective ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).map f).hom →
      Function.Surjective f.hom)
    {M N T : ModuleCat.{max v u} R} (hM : P M) (hN : P N) (hT : P T)
    (f : M ⟶ N)
    (e : (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj M ⊞
      (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj T ≅
      (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj N)
    (he : biprod.inl ≫ e.hom = (ModuleCat.extendScalars (Ideal.Quotient.mk I)).map f) :
    ∃ a : M ⊞ T ≅ N, biprod.inl ≫ a.hom = f := by
  let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
  have : Module.Projective R T := hp T hT
  have : Projective T := inferInstance
  obtain ⟨g, hg⟩ := exists_reduction_map I (biprod.inr ≫ e.hom)
  let a := biprod.desc f g
  have ha : F.map a = (F.mapBiprod M T).hom ≫ e.hom := by
    rw [← biprod.mapBiprod_hom_desc]
    congr 1
    apply biprod.hom_ext'
    · simpa only [biprod.inl_desc] using he.symm
    · simpa only [biprod.inr_desc] using hg
  have : IsIso (F.map a) := by rw [ha]; infer_instance
  have : IsIso a := isIso_of_isIso_map F P hp hs (hsum M T hM hT) hN a
  exact ⟨asIso a, by simp [a]⟩

/-- A map between acyclic complexes is a quasi-isomorphism. -/
private theorem quasiIso_of_exact
    {C : Type*} [Category C] [Abelian C]
    {A B : CochainComplex C ℤ} (f : A ⟶ B)
    (hA : ∀ i, A.ExactAt i) (hB : ∀ i, B.ExactAt i) : QuasiIso f := by
  constructor
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact IsZero.isIso (hA i).isZero_homology (hB i).isZero_homology _

/-- A map from the reduction of a K-projective complex with projective terms into the reduction
of an acyclic complex lifts to a map of complexes. -/
private theorem exists_complex_map_of_reduction
    {R : Type u} [CommRing R] (I : Ideal R)
    (K A : CochainComplex (ModuleCat.{max v u} R) ℤ)
    [K.IsKProjective] [∀ i, Projective (K.X i)]
    (hA : ∀ i, A.ExactAt i)
    (hFA : ∀ i, (((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj A).ExactAt i)
    (f : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ⟶
      ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj A) :
    ∃ g : K ⟶ A, ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map g = f := by
  let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
  let G := ModuleCat.restrictScalars (Ideal.Quotient.mk I)
  let FC := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let GC := G.mapHomologicalComplex (ComplexShape.up ℤ)
  let adj := ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)
  let unit (B : CochainComplex (ModuleCat.{max v u} R) ℤ) : B ⟶ GC.obj (FC.obj B) := {
    f := fun i => adj.unit.app (B.X i)
    comm' := fun i j _ => (adj.unit.naturality (B.d i j)) }
  have hGFA : ∀ i, (GC.obj (FC.obj A)).ExactAt i := by
    intro i
    rw [HomologicalComplex.exactAt_iff]
    exact ModuleCat.restrictScalars_map_exact (Ideal.Quotient.mk I) _
      ((HomologicalComplex.exactAt_iff _ i).1 (hFA i))
  have : QuasiIso (unit A) := quasiIso_of_exact _ hA hGFA
  have hepi (i : ℤ) : Epi ((unit A).f i) := reductionUnit_epi I _
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.exists_lift_of_quasiIso
    (unit A) (unit K ≫ GC.map f)).2 (fun _ => inferInstance) hepi
  refine ⟨g, ?_⟩
  ext i : 1
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit]
  exact (adj.unit.naturality (g.f i)).symm.trans
    (congrArg (fun h => h.f i) hg)

/-- The mapping cone of a quasi-isomorphism is acyclic. -/
private theorem exactAt_mappingCone_of_quasiIso
    {C : Type*} [Category C] [Abelian C]
    {X Y : CochainComplex C ℤ} (f : X ⟶ Y) [QuasiIso f] :
    ∀ i, (CochainComplex.mappingCone f).ExactAt i := by
  have hf : (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) := by
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]
    exact (show QuasiIso f from inferInstance)
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at hf
  have h := ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).1 hf
  exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt _).1 h

/-- A complex whose terms are each isomorphic to an object satisfying `P` is isomorphic to a
complex all of whose terms satisfy `P`. -/
private theorem exists_iso_with_terms
    {C : Type*} [Category C] [HasZeroMorphisms C]
    (P : C → Prop) (D : CochainComplex C ℤ)
    (hterms : ∀ i, ∃ M, P M ∧ Nonempty (M ≅ D.X i)) :
    ∃ B : CochainComplex C ℤ, (∀ i, P (B.X i)) ∧ Nonempty (B ≅ D) := by
  classical
  choose M hM e using hterms
  let e (i : ℤ) := (e i).some
  let B : CochainComplex C ℤ := {
    X := M
    d := fun i j => (e i).hom ≫ D.d i j ≫ (e j).inv
    shape := fun i j h => by rw [D.shape i j h]; simp
    d_comp_d' := fun i j k _ _ => by simp }
  exact ⟨B, hM, ⟨HomologicalComplex.Hom.isoOfComponents e (by intros; simp [B])⟩⟩

/-- If `f` is degreewise the inclusion of a summand, the cokernel of `f` is degreewise the
complementary summand. -/
private theorem exists_cokernel_term_iso
    {C : Type*} [Category C] [Abelian C]
    {K A : CochainComplex C ℤ} (f : K ⟶ A) (i : ℤ) (T : C)
    (a : K.X i ⊞ T ≅ A.X i) (ha : biprod.inl ≫ a.hom = f.f i) :
    Nonempty ((cokernel f).X i ≅ T) := by
  refine ⟨PreservesCokernel.iso (HomologicalComplex.eval C (ComplexShape.up ℤ) i) f ≪≫
    cokernel.mapIso (f.f i) biprod.inl (Iso.refl _) a.symm ?_ ≪≫ cokernelBiprodInlIso⟩
  simp [← ha]

/-- An acyclic complex is zero in the derived category. -/
private theorem isZero_derived_of_exact
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (A : CochainComplex C ℤ) (hA : ∀ i, A.ExactAt i) :
    IsZero (DerivedCategory.Q.obj A) := by
  have : QuasiIso (0 : (0 : CochainComplex C ℤ) ⟶ A) :=
    quasiIso_of_exact _ (fun i => HomologicalComplex.ExactAt.of_isZero (by
      exact (HomologicalComplex.eval C (ComplexShape.up ℤ) i).map_isZero (isZero_zero _))) hA
  exact (DerivedCategory.Q.map_isZero (isZero_zero _)).of_iso
    (asIso (DerivedCategory.Q.map (0 : (0 : CochainComplex C ℤ) ⟶ A))).symm

/-- The rotated cone short complex of `δ` is short exact. -/
private theorem shortExact_triangleRotateShortComplex
    {C : Type*} [Category C] [Abelian C] {X Y : CochainComplex C ℤ} (δ : X ⟶ Y) :
    (CochainComplex.mappingCone.triangleRotateShortComplex δ).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun i => (CochainComplex.mappingCone.triangleRotateShortComplexSplitting δ i).shortExact)

/-- Identify the reduction of the cokernel of `f` with the shift of `E`, when the reduction of
the target of `f` is the mapping cone of `δ : E ⟶ ...` and `f` reduces to its inclusion. -/
private noncomputable def reductionCokernelIso
    {R : Type u} [CommRing R] (I : Ideal R)
    {K A : CochainComplex (ModuleCat.{max v u} R) ℤ}
    {E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ}
    (δ : E ⟶ ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)
    (f : K ⟶ A)
    (e : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj A ≅ CochainComplex.mappingCone δ)
    (he : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f ≫ e.hom = CochainComplex.mappingCone.inr δ) :
    ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cokernel f) ≅ E⟦(1 : ℤ)⟧ := by
  let F := (ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let S := CochainComplex.mappingCone.triangleRotateShortComplex δ
  exact PreservesCokernel.iso F f ≪≫
    cokernel.mapIso (F.map f) S.f (Iso.refl _) e (he.trans (Category.id_comp _).symm) ≪≫
    (cokernelIsCokernel S.f).coconePointUniqueUpToIso
      (shortExact_triangleRotateShortComplex δ).gIsCokernel

/-- The identification `reductionCokernelIso` is compatible with the projection to the cokernel
and the connecting map of the rotated cone triangle. -/
private theorem reductionCokernelIso_π
    {R : Type u} [CommRing R] (I : Ideal R)
    {K A : CochainComplex (ModuleCat.{max v u} R) ℤ}
    {E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ}
    (δ : E ⟶ ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)
    (f : K ⟶ A)
    (e : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj A ≅ CochainComplex.mappingCone δ)
    (he : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f ≫ e.hom = CochainComplex.mappingCone.inr δ) :
    ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (cokernel.π f) ≫ (reductionCokernelIso I δ f e he).hom =
        e.hom ≫ (CochainComplex.mappingCone.triangle δ).mor₃ := by
  dsimp only [reductionCokernelIso, Iso.trans, cokernel.mapIso, Iso.refl, cokernel.map]
  simp only [Category.assoc, PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc_assoc]
  congr 1
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (CochainComplex.mappingCone.triangleRotateShortComplex δ).f)
    (shortExact_triangleRotateShortComplex δ).gIsCokernel WalkingParallelPair.one

private theorem mappingCone_desc_comp_eq_map_comp_desc {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {K A M B S : CochainComplex C ℤ} {φ : K ⟶ A} {j : K ⟶ M} {e : A ⟶ M}
    (he : φ ≫ e = 𝟙 K ≫ j) {p : A ⟶ B} {i : B ⟶ S} {s : M ⟶ S}
    (hp : CochainComplex.HomComplex.δ (-1) 0 (0 : CochainComplex.HomComplex.Cochain K B (-1)) =
      CochainComplex.HomComplex.Cochain.ofHom (φ ≫ p))
    (hs : j ≫ s = 0)
    (h : p ≫ i = e ≫ s) :
    CochainComplex.mappingCone.desc φ 0 p hp ≫ i =
      CochainComplex.mappingCone.map φ j (𝟙 K) e he ≫ CochainComplex.mappingCone.desc j 0 s
          (by rw [hs, CochainComplex.HomComplex.δ_zero,
            CochainComplex.HomComplex.Cochain.ofHom_zero]) := by
  ext n : 1
  apply CochainComplex.mappingCone.ext_from _ (n + 1) n rfl
  · simp [CochainComplex.mappingCone.map]
  · simpa [CochainComplex.mappingCone.map] using HomologicalComplex.congr_hom h n

private theorem reductionCokernelIso_comp_rotate
    {R : Type u} [CommRing R] (I : Ideal R)
    {K A : CochainComplex (ModuleCat.{max v u} R) ℤ}
    {E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ}
    (δ : E ⟶ ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)
    (f : K ⟶ A)
    (e : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj A ≅ CochainComplex.mappingCone δ)
    (he : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f ≫ e.hom = CochainComplex.mappingCone.inr δ) :
    let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
    let FC := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let ψ := CochainComplex.mappingCone.map (FC.map f) (CochainComplex.mappingCone.inr δ)
      (𝟙 _) e.hom (he.trans (Category.id_comp _).symm)
    let c := (CochainComplex.mappingCone.mapHomologicalComplexIso f F).hom ≫ ψ
    let r := CochainComplex.mappingCone.rotateHomotopyEquiv δ
    FC.map (CochainComplex.mappingCone.descShortComplex
      (ShortComplex.cokernelSequence f)) ≫ (reductionCokernelIso I δ f e he).hom =
    c ≫ r.inv := by
  intro F FC ψ c r
  rw [← CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact mappingCone_desc_comp_eq_map_comp_desc _ _
    (CochainComplex.mappingCone.inr_triangleδ δ) (reductionCokernelIso_π I δ f e he)

private theorem map_triangle_mor₃_eq
    {R : Type u} [CommRing R] (I : Ideal R)
    {K A : CochainComplex (ModuleCat.{max v u} R) ℤ}
    {E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ}
    (δ : E ⟶ ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)
    (f : K ⟶ A)
    (e : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj A ≅ CochainComplex.mappingCone δ)
    (he : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f ≫ e.hom = CochainComplex.mappingCone.inr δ) :
    let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
    let FC := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let ψ := CochainComplex.mappingCone.map (FC.map f) (CochainComplex.mappingCone.inr δ)
      (𝟙 _) e.hom (he.trans (Category.id_comp _).symm)
    let c := (CochainComplex.mappingCone.mapHomologicalComplexIso f F).hom ≫ ψ
    FC.map (CochainComplex.mappingCone.triangle f).mor₃ ≫
    (FC.commShiftIso 1).hom.app K =
      c ≫ (CochainComplex.mappingCone.triangle (CochainComplex.mappingCone.inr δ)).mor₃ := by
  intro F FC ψ c
  rw [CochainComplex.mappingCone.map_δ]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) (Eq.symm ?_)
  have ht : (CochainComplex.mappingCone.triangle (FC.map f)).mor₃ ≫
      (𝟙 (FC.obj K))⟦(1 : ℤ)⟧' =
      ψ ≫ (CochainComplex.mappingCone.triangle (CochainComplex.mappingCone.inr δ)).mor₃ :=
    (CochainComplex.mappingCone.triangleMap (FC.map f)
      (CochainComplex.mappingCone.inr δ) (𝟙 _) e.hom
        (he.trans (Category.id_comp _).symm)).comm₃
  exact (((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id _)).symm.trans ht).symm

/-- The connecting map of the cone triangle of `f` agrees, up to homotopy and up to sign, with
the composite of the cokernel comparison and `δ⟦1⟧` after reduction. -/
private noncomputable def reductionConeHomotopy
    {R : Type u} [CommRing R] (I : Ideal R)
    {K A : CochainComplex (ModuleCat.{max v u} R) ℤ}
    {E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ}
    (δ : E ⟶ ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)
    (f : K ⟶ A)
    (e : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj A ≅ CochainComplex.mappingCone δ)
    (he : ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f ≫ e.hom = CochainComplex.mappingCone.inr δ) :
    let FC := (ModuleCat.extendScalars (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)
    Homotopy
      (FC.map (CochainComplex.mappingCone.triangle f).mor₃ ≫ (FC.commShiftIso 1).hom.app K)
      (-(FC.map (CochainComplex.mappingCone.descShortComplex
          (ShortComplex.cokernelSequence f)) ≫
        (reductionCokernelIso I δ f e he).hom ≫ δ⟦(1 : ℤ)⟧')) := by
  dsimp only
  let F := ModuleCat.extendScalars (Ideal.Quotient.mk I)
  let FC := F.mapHomologicalComplex (ComplexShape.up ℤ)
  have he' : FC.map f ≫ e.hom = 𝟙 _ ≫ CochainComplex.mappingCone.inr δ :=
    he.trans (Category.id_comp _).symm
  let ψ := CochainComplex.mappingCone.map (FC.map f) (CochainComplex.mappingCone.inr δ)
    (𝟙 _) e.hom he'
  let c := (CochainComplex.mappingCone.mapHomologicalComplexIso f F).hom ≫ ψ
  let r := CochainComplex.mappingCone.rotateHomotopyEquiv δ
  have hq := reductionCokernelIso_comp_rotate I δ f e he
  have ha := map_triangle_mor₃_eq I δ f e he
  let g := (CochainComplex.mappingCone.triangle (CochainComplex.mappingCone.inr δ)).mor₃
  have hr : r.hom ≫ g = -δ⟦(1 : ℤ)⟧' := CochainComplex.mappingCone.rotateHomotopyEquiv_comm₃ δ
  have hs : c ≫ (r.inv ≫ r.hom) ≫ g = -((c ≫ r.inv) ≫ δ⟦(1 : ℤ)⟧') :=
    ((congrArg (c ≫ ·) ((Category.assoc _ _ _).trans (congrArg (r.inv ≫ ·) hr))).trans
      (Category.assoc _ _ _).symm).trans (Preadditive.comp_neg _ _)
  exact ((Homotopy.ofEq (ha.trans (congrArg (c ≫ ·) (Category.id_comp g).symm))).trans
    ((r.homotopyInvHomId.compRight g).symm.compLeft c)).trans (Homotopy.ofEq (hs.trans
      (congrArg Neg.neg ((congrArg (· ≫ δ⟦(1 : ℤ)⟧') hq.symm).trans (Category.assoc _ _ _)))))

/-- Unshift the homotopy of `reductionConeHomotopy` into an equality in the derived category. -/
private theorem map_unshift_homotopy
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
    {K A B : CochainComplex C ℤ} {E : CochainComplex D ℤ}
    (q : A ⟶ B) (a : A ⟶ K⟦(1 : ℤ)⟧)
    (e : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj B ≅ E⟦(1 : ℤ)⟧)
    (δ : E ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (H : Homotopy
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso 1).hom.app K)
      (-((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q ≫ e.hom ≫ δ⟦(1 : ℤ)⟧'))) :
    let FC := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let red := (FC.commShiftIso (-1)).app B ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso e ≪≫
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).app E
    DerivedCategory.Q.map (FC.map (-(a⟦(-1 : ℤ)⟧' ≫
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).hom.app K))) =
      DerivedCategory.Q.map (FC.map (q⟦(-1 : ℤ)⟧')) ≫
        DerivedCategory.Q.map red.hom ≫ DerivedCategory.Q.map δ := by
  dsimp only
  let FC := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let cK := (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).hom.app K
  let cE := (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).hom.app E
  let cFK := (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).hom.app (FC.obj K)
  have hl : (FC.commShiftIso (-1)).hom.app A ≫
      (FC.map a ≫ (FC.commShiftIso 1).hom.app K)⟦(-1 : ℤ)⟧' ≫ cFK =
        FC.map (a⟦(-1 : ℤ)⟧' ≫ cK) := by
    simp only [Functor.map_comp, Category.assoc]
    rw [← Functor.commShiftIso_hom_naturality_assoc]
    rw [Functor.map_shiftFunctorCompIsoId_hom_app]
  have hr : (FC.commShiftIso (-1)).hom.app A ≫
      (-(FC.map q ≫ e.hom ≫ δ⟦(1 : ℤ)⟧'))⟦(-1 : ℤ)⟧' ≫ cFK =
        -(FC.map (q⟦(-1 : ℤ)⟧') ≫ (FC.commShiftIso (-1)).hom.app B ≫
          e.hom⟦(-1 : ℤ)⟧' ≫ cE ≫ δ) := by
    simp only [Functor.map_neg, Functor.map_comp, Preadditive.comp_neg,
      Preadditive.neg_comp, Category.assoc]
    rw [← Functor.commShiftIso_hom_naturality_assoc]
    congr 1
    rw [show (δ⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫ cFK = cE ≫ δ from
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).hom.naturality δ]
  have hh := DerivedCategory.Q_map_eq_of_homotopy D
    (((H.shift (-1)).compLeft ((FC.commShiftIso (-1)).hom.app A)).compRight cFK)
  simp only [Category.assoc] at hh
  rw [hl, hr] at hh
  simpa only [Functor.map_neg, Functor.map_comp, neg_neg, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Category.assoc] using congrArg Neg.neg hh

/-- The reduction modulo `I` of modules. -/
private noncomputable abbrev reduction {R : Type u} [CommRing R] (I : Ideal R) :
    ModuleCat.{max v u} R ⥤ ModuleCat.{max v u} (R ⧸ I) :=
  ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)

/-- The reduction modulo `I` of complexes. -/
private noncomputable abbrev reductionComplex {R : Type u} [CommRing R] (I : Ideal R) :
    CochainComplex (ModuleCat.{max v u} R) ℤ ⥤ CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ :=
  (reduction.{u, v} I).mapHomologicalComplex (ComplexShape.up ℤ)

private theorem exists_isStrictlyLE_mappingCone {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] {E : CochainComplex D ℤ}
    {K : CochainComplex C ℤ} (δ : E ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (hE : ∃ b, E.IsStrictlyLE b) (bK : ℤ) [K.IsStrictlyLE bK] :
    ∃ b, (CochainComplex.mappingCone δ).IsStrictlyLE b := by
  obtain ⟨bE, hbE⟩ := hE
  refine ⟨max bE bK, (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
    (CochainComplex.mappingCone.isZero_X_iff δ i).2 ?_⟩
  exact ⟨E.isZero_of_isStrictlyLE bE _ (by lia),
    F.map_isZero (K.isZero_of_isStrictlyLE bK i (by lia))⟩

/-- The terms of the mapping cone of `δ : E ⟶ F(K)`, when those of `E[1]` are values of `F`. -/
private noncomputable def mappingConeXIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] {E : CochainComplex D ℤ}
    {K : CochainComplex C ℤ} (δ : E ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (i : ℤ) {T : C} (eT : (E⟦(1 : ℤ)⟧).X i ≅ F.obj T) :
    F.obj (K.X i) ⊞ F.obj T ≅ (CochainComplex.mappingCone δ).X i :=
  biprod.mapIso (Iso.refl _) eT.symm ≪≫
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting δ i).isoBinaryBiproduct.symm

private theorem inl_mappingConeXIso_hom {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] {E : CochainComplex D ℤ}
    {K : CochainComplex C ℤ} (δ : E ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (i : ℤ) {T : C} (eT : (E⟦(1 : ℤ)⟧).X i ≅ F.obj T) :
    biprod.inl ≫ (mappingConeXIso F δ i eT).hom = (CochainComplex.mappingCone.inr δ).f i :=
  (biprod.inl_map_assoc _ _ _).trans ((Category.id_comp _).trans (biprod.inl_desc _ _))

/-- The mapping cone of `δ` lifts to an acyclic complex, together with the inclusion of the
reduction of `K`. -/
private theorem exists_acyclic_lift_mappingCone {R : Type u} [CommRing R] (I : Ideal R)
    (P : ModuleCat.{max v u} R → Prop) (hPprojective : ∀ M, P M → Module.Projective R M)
    (hPsum : ∀ M₁ M₂, (P M₁ ∧ P (M₁ ⊞ M₂)) ↔ (P M₁ ∧ P M₂))
    (hPsurjective : ∀ (M₁ M₂ : ModuleCat.{max v u} R) (f : M₁ ⟶ M₂), P M₁ → P M₂ →
      Function.Surjective ((reduction I).map f).hom → Function.Surjective f.hom)
    {K : CochainComplex (ModuleCat.{max v u} R) ℤ} [K.IsKProjective] [∀ i, Projective (K.X i)]
    (hK : ∀ i, P (K.X i)) (bK : ℤ) [K.IsStrictlyLE bK]
    {E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ} (hE : ∃ b, E.IsStrictlyLE b)
    (δ : E ⟶ (reductionComplex I).obj K) [QuasiIso δ] {T : ℤ → ModuleCat.{max v u} R}
    (hT : ∀ i, P (T i)) (eT : ∀ i, (E⟦(1 : ℤ)⟧).X i ≅ (reduction I).obj (T i)) :
    ∃ (A : CochainComplex (ModuleCat.{max v u} R) ℤ) (f : K ⟶ A)
      (eA : (reductionComplex I).obj A ≅ CochainComplex.mappingCone δ),
      (∀ i, P (A.X i)) ∧ (∃ b, A.IsStrictlyLE b) ∧ (∀ i, A.ExactAt i) ∧
        (reductionComplex I).map f ≫ eA.hom = CochainComplex.mappingCone.inr δ := by
  have hC : ∀ i, (CochainComplex.mappingCone δ).ExactAt i := exactAt_mappingCone_of_quasiIso δ
  obtain ⟨A, hA, hAbdd, hAexact, ⟨eA⟩⟩ :=
    LiftAcyclic.exists_lift_acyclic_complex I P hPprojective
      (fun M N hM hMN ↦ ((hPsum M N).1 ⟨hM, hMN⟩).2) hPsurjective _
      (exists_isStrictlyLE_mappingCone (reduction I) δ hE bK) hC fun i ↦
        ⟨K.X i ⊞ T i, ((hPsum _ _).2 ⟨hK i, hT i⟩).2,
          ⟨(mappingConeXIso (reduction I) δ i (eT i)).symm ≪≫
            ((reduction I).mapBiprod _ _).symm⟩⟩
  obtain ⟨f, hf⟩ := exists_complex_map_of_reduction I K A hAexact
    (fun i ↦ (hC i).of_iso eA.symm) (CochainComplex.mappingCone.inr δ ≫ eA.inv)
  exact ⟨A, f, eA, hA, hAbdd, hAexact, (hf =≫ eA.hom).trans
    ((Category.assoc _ _ _).trans ((_ ≫= eA.inv_hom_id).trans (Category.comp_id _)))⟩

/-- The terms of the acyclic lift `A` split off those of `K`. -/
private theorem exists_biprod_iso_of_lift {R : Type u} [CommRing R] (I : Ideal R)
    (P : ModuleCat.{max v u} R → Prop) (hPprojective : ∀ M, P M → Module.Projective R M)
    (hPsum : ∀ M₁ M₂, (P M₁ ∧ P (M₁ ⊞ M₂)) ↔ (P M₁ ∧ P M₂))
    (hPsurjective : ∀ (M₁ M₂ : ModuleCat.{max v u} R) (f : M₁ ⟶ M₂), P M₁ → P M₂ →
      Function.Surjective ((reduction I).map f).hom → Function.Surjective f.hom)
    {K A : CochainComplex (ModuleCat.{max v u} R) ℤ} (hK : ∀ i, P (K.X i)) (hA : ∀ i, P (A.X i))
    {E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ} (δ : E ⟶ (reductionComplex I).obj K)
    {T : ℤ → ModuleCat.{max v u} R} (hT : ∀ i, P (T i))
    (eT : ∀ i, (E⟦(1 : ℤ)⟧).X i ≅ (reduction I).obj (T i)) (f : K ⟶ A)
    (eA : (reductionComplex I).obj A ≅ CochainComplex.mappingCone δ)
    (hf : (reductionComplex I).map f ≫ eA.hom = CochainComplex.mappingCone.inr δ) (i : ℤ) :
    ∃ a : K.X i ⊞ T i ≅ A.X i, biprod.inl ≫ a.hom = f.f i := by
  apply exists_biprod_iso_of_reduction I P hPprojective
    (fun M N hM hN ↦ ((hPsum M N).2 ⟨hM, hN⟩).2) hPsurjective (hK i) (hA i) (hT i) (f.f i)
    (mappingConeXIso (reduction I) δ i (eT i) ≪≫ (HomologicalComplex.Hom.isoApp eA i).symm)
  have h : (reduction I).map (f.f i) ≫ (HomologicalComplex.Hom.isoApp eA i).hom =
    (CochainComplex.mappingCone.inr δ).f i := HomologicalComplex.congr_hom hf i
  exact ((Category.assoc _ _ _).symm.trans (inl_mappingConeXIso_hom (reduction I) δ i (eT i)
    =≫ _)).trans ((Iso.comp_inv_eq _).2 h.symm)

private theorem isIso_of_isIso_comp_hom {C : Type*} [Category* C] {X Y Z : C} {f : X ⟶ Y}
    (e : Y ≅ Z) (h : IsIso (f ≫ e.hom)) : IsIso f :=
  IsIso.of_isIso_comp_right f e.hom

private theorem shortExact_cokernelSequence {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (f : X ⟶ Y) [Mono f] : (ShortComplex.cokernelSequence f).ShortExact where
  exact := ShortComplex.cokernelSequence_exact f
  mono_f := (inferInstance : Mono f)

/-- The connecting morphism of a monomorphism into an acyclic complex is a quasi-isomorphism. -/
private theorem quasiIso_mappingCone_triangle_mor₃ {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K A : CochainComplex C ℤ} (f : K ⟶ A) [Mono f]
    (hA : ∀ i, A.ExactAt i) : QuasiIso (CochainComplex.mappingCone.triangle f).mor₃ := by
  have hS := shortExact_cokernelSequence f
  have := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have h₁ : IsIso (DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex
    (ShortComplex.cokernelSequence f))) := inferInstance
  have h₂ : IsIso (DerivedCategory.triangleOfSESδ hS) :=
    ((DerivedCategory.triangleOfSES hS).isZero₂_iff_isIso₃
      (DerivedCategory.triangleOfSES_distinguished hS)).1 (isZero_derived_of_exact A hA)
  have h : IsIso (DerivedCategory.Q.map (CochainComplex.mappingCone.triangle f).mor₃ ≫
      (DerivedCategory.Q.commShiftIso 1).hom.app K) :=
    DerivedCategory.descShortComplex_triangleOfSESδ hS ▸ IsIso.comp_isIso' h₁ h₂
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1
    (isIso_of_isIso_comp_hom ((DerivedCategory.Q.commShiftIso 1).app K) h)

/-- The reduction of the shift of `cokernel f` is `E`. -/
private noncomputable def reductionCokernelShiftIso {R : Type u} [CommRing R] (I : Ideal R)
    {K A : CochainComplex (ModuleCat.{max v u} R) ℤ}
    {E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ} (δ : E ⟶ (reductionComplex I).obj K)
    (f : K ⟶ A) (e : (reductionComplex I).obj A ≅ CochainComplex.mappingCone δ)
    (he : (reductionComplex I).map f ≫ e.hom = CochainComplex.mappingCone.inr δ) :
    (reductionComplex I).obj ((cokernel f)⟦(-1 : ℤ)⟧) ≅ E :=
  ((reductionComplex I).commShiftIso (-1)).app _ ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso (reductionCokernelIso I δ f e he) ≪≫
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).app E

private theorem quasiIso_shift_descShortComplex {C : Type*} [Category* C] [Abelian C]
    {K A : CochainComplex C ℤ} (f : K ⟶ A) [Mono f] :
    QuasiIso ((CochainComplex.mappingCone.descShortComplex
      (ShortComplex.cokernelSequence f))⟦(-1 : ℤ)⟧') := by
  have := CochainComplex.mappingCone.quasiIso_descShortComplex (shortExact_cokernelSequence f)
  infer_instance

private theorem quasiIso_neg_shift_comp {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {X K : CochainComplex C ℤ} {a : X ⟶ K⟦(1 : ℤ)⟧} (_ : QuasiIso a) :
    QuasiIso (-(a⟦(-1 : ℤ)⟧' ≫
      (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).hom.app K)) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_neg]
  let g := DerivedCategory.Q.map (a⟦(-1 : ℤ)⟧' ≫
    (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by lia)).hom.app K)
  have : IsIso g := inferInstance
  exact ⟨⟨-inv g, by simp [g], by simp [g]⟩⟩

/-- Two quasi-isomorphisms `q : X ⟶ B` and `a : X ⟶ K` give an isomorphism of `B` and `K` in the
derived category, compatible with a morphism `r` between the reductions. -/
private theorem exists_iso_comparison_comp {R : Type u} [CommRing R] {I : Ideal R}
    (D : TotalDerivedExtensionScalars.{u, v, u} (Ideal.Quotient.mk I))
    {X B K : CochainComplex (ModuleCat.{max v u} R) ℤ} {q : X ⟶ B} {a : X ⟶ K} (_ : QuasiIso q)
    (_ : QuasiIso a) {r : DerivedCategory.Q.obj ((reductionComplex I).obj B) ⟶
      DerivedCategory.Q.obj ((reductionComplex I).obj K)}
    (h : DerivedCategory.Q.map ((reductionComplex I).map a) =
      DerivedCategory.Q.map ((reductionComplex I).map q) ≫ r) :
    ∃ e : DerivedCategory.Q.obj B ≅ DerivedCategory.Q.obj K,
      D.comparison.app B ≫ r = D.functor.map e.hom ≫ D.comparison.app K := by
  let eq := asIso (DerivedCategory.Q.map q)
  refine ⟨eq.symm ≪≫ asIso (DerivedCategory.Q.map a),
    (cancel_epi (D.functor.mapIso eq).hom).1 ?_⟩
  refine ((Category.assoc _ _ _).symm.trans (D.comparison.naturality q =≫ r)).trans
    ((Category.assoc _ _ _).trans ((_ ≫= h.symm).trans ?_))
  refine (D.comparison.naturality a).symm.trans ?_
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  exact (congrArg D.functor.map (eq.hom_inv_id_assoc _).symm).trans (D.functor.map_comp _ _)

private theorem comp_comp_eq_map_comp {D₁ D₂ : Type*} [Category* D₁] [Category* D₂] (G : D₁ ⥤ D₂)
    {L B K K₀ : D₁} {u : L ⟶ B} {v : B ⟶ K} (k : K ≅ K₀) {L' B' K' E : D₂} {cL : G.obj L ⟶ L'}
    {cB : G.obj B ⟶ B'} {cK : G.obj K ⟶ K'} (hc : IsIso cK) {u' : L' ⟶ B'} {r : B' ⟶ E}
    {g : E ⟶ G.obj K₀} {d : E ⟶ K'} (hu : G.map u ≫ cB = cL ≫ u')
    (hB : cB ≫ r ≫ d = G.map v ≫ cK) (hg : g ≫ G.map k.inv ≫ cK = d) :
    cL ≫ (u' ≫ r) ≫ g = G.map (u ≫ v ≫ k.hom) := by
  rw [← cancel_mono (G.map k.inv ≫ cK)]
  simp only [Category.assoc, hg, G.map_comp, Iso.hom_inv_id_map_assoc, ← hB]
  rw [← reassoc_of% hu]

private theorem isStrictlyLE_shift_cokernel {C : Type*} [Category* C] [Abelian C]
    {K A : CochainComplex C ℤ} (f : K ⟶ A) (b : ℤ) [A.IsStrictlyLE b] :
    ((cokernel f)⟦(-1 : ℤ)⟧).IsStrictlyLE (b + 1) := by
  have : (cokernel f).IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
    IsZero.of_epi ((cokernel.π f).f i) (A.isZero_of_isStrictlyLE b i hi)
  exact (cokernel f).isStrictlyLE_shift b (-1) (b + 1) (by lia)

/-- Lift a prescribed derived identification along with the reduced complex. The comparison
square commutes for the chosen complex isomorphism and the chosen derived representative. -/
theorem exists_boundedAbove_lift_representing_iso
    {R : Type u} [CommRing R] (I : Ideal R)
    (D : TotalDerivedExtensionScalars.{u, v, u} (Ideal.Quotient.mk I))
    (P : ModuleCat.{max v u} R → Prop)
    (K : DerivedCategory (ModuleCat.{max v u} R))
    (E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ)
    (hPprojective : ∀ M, P M → Module.Projective R M)
    (hPsum : ∀ M₁ M₂, (P M₁ ∧ P (M₁ ⊞ M₂)) ↔ (P M₁ ∧ P M₂))
    (hPsurjective : ∀ (M₁ M₂ : ModuleCat.{max v u} R) (f : M₁ ⟶ M₂),
      P M₁ → P M₂ →
      Function.Surjective
          (((ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)).map f).hom) →
        Function.Surjective f.hom)
    (hEbdd : ∃ b, E.IsStrictlyLE b)
    (hEterms : ∀ i, ∃ M, P M ∧ Nonempty
      (E.X i ≅
        (ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)).obj M))
    (eGiven : (DerivedCategory.Q).obj E ≅
      D.functor.obj K)
    (hKrep : ∃ KC : CochainComplex (ModuleCat.{max v u} R) ℤ,
      (∀ i, P (KC.X i)) ∧ (∃ b, KC.IsStrictlyLE b) ∧
        Nonempty ((DerivedCategory.Q).obj KC ≅ K)) :
    ∃ PC : CochainComplex (ModuleCat.{max v u} R) ℤ,
      (∀ i, P (PC.X i)) ∧
      (∃ b, PC.IsStrictlyLE b) ∧
      ∃ eRed :
        ((ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj PC ≅ E,
      ∃ eK : (DerivedCategory.Q).obj PC ≅ K,
        (D).comparison.app PC ≫
            DerivedCategory.Q.map eRed.hom ≫ eGiven.hom =
        (D).functor.map eK.hom := by
  obtain ⟨KC, hKC, ⟨bK, hbK⟩, ⟨eK⟩⟩ := hKrep
  have (i : ℤ) : Module.Projective R (KC.X i) := hPprojective _ (hKC i)
  have : KC.IsKProjective := CochainComplex.isKProjective_of_projective KC bK
  have : E.IsKProjective := isKProjective_of_reduction_terms I P E hPprojective hEbdd hEterms
  have hc : IsIso (D.comparison.app KC) := D.comparison_isIso_of_projective KC bK
  obtain ⟨δ, hδ, hδeq⟩ := exists_quasiIso_of_derived_iso E ((reductionComplex I).obj KC)
    (eGiven ≪≫ D.functor.mapIso eK.symm ≪≫ @asIso _ _ _ _ (D.comparison.app KC) hc)
  have hT (i : ℤ) : ∃ T, P T ∧ Nonempty ((E⟦(1 : ℤ)⟧).X i ≅ (reduction I).obj T) :=
    (hEterms (i + 1)).imp fun M hM ↦
      ⟨hM.1, hM.2.map fun e ↦ E.shiftFunctorObjXIso 1 i (i + 1) rfl ≪≫ e⟩
  choose T hT eT using hT
  obtain ⟨A, f, eA, hA, ⟨bA, hbA⟩, hAexact, hf⟩ := exists_acyclic_lift_mappingCone I P hPprojective
    hPsum hPsurjective hKC bK hEbdd δ hT fun i ↦ (eT i).some
  choose a ha using exists_biprod_iso_of_lift I P hPprojective hPsum hPsurjective hKC hA δ hT
    (fun i ↦ (eT i).some) f eA hf
  have : Mono f := HomologicalComplex.mono_of_mono_f f fun i ↦ ha i ▸ inferInstance
  obtain ⟨PC, hPC, ⟨ePC⟩⟩ := exists_iso_with_terms P ((cokernel f)⟦(-1 : ℤ)⟧) fun i ↦
    ⟨T (i + -1), hT _, ⟨((cokernel f).shiftFunctorObjXIso (-1) i (i + -1) rfl ≪≫
      (exists_cokernel_term_iso f _ _ (a _) (ha _)).some).symm⟩⟩
  obtain ⟨eB, heB⟩ := exists_iso_comparison_comp D
    (quasiIso_shift_descShortComplex f)
    (quasiIso_neg_shift_comp (quasiIso_mappingCone_triangle_mor₃ f hAexact))
    (map_unshift_homotopy (reduction I) _ _ (reductionCokernelIso I δ f eA hf) δ
      (reductionConeHomotopy I δ f eA hf))
  have := isStrictlyLE_shift_cokernel f bA
  refine ⟨PC, hPC, ⟨bA + 1, CochainComplex.isStrictlyLE_of_iso ePC.symm _⟩,
    (reductionComplex I).mapIso ePC ≪≫
      reductionCokernelShiftIso I δ f eA hf, DerivedCategory.Q.mapIso ePC ≪≫ eB ≪≫ eK, ?_⟩
  exact (_ ≫= (DerivedCategory.Q.map_comp _ _ =≫ _)).trans (comp_comp_eq_map_comp D.functor eK hc
    (D.comparison.naturality ePC.hom) heB hδeq.symm)

/-- The general form of [stacks 0BCA], for an arbitrary total derived extension-of-scalars datum
`D` along `R → R ⧸ I`: let `I ⊆ R` and let `P` be a class of projective `R`-modules, closed under
finite direct sums and complementary summands, such that surjectivity modulo `I` lifts to
surjectivity. A bounded above complex `E` of `R / I`-modules whose terms are reductions of
modules in `P`, and which represents `D.functor.obj K`, lifts to a bounded above complex with
terms in `P` representing `K`, provided `K` already has some such representative.

The source statement, for the canonical datum, is
`DCAG.Perfect.exists_boundedAbove_lift_representing`. -/
theorem exists_boundedAbove_lift_representing_of_datum
    {R : Type u} [CommRing R] (I : Ideal R)
    (D : TotalDerivedExtensionScalars.{u, v, u} (Ideal.Quotient.mk I))
    (P : ModuleCat.{max v u} R → Prop)
    (K : DerivedCategory (ModuleCat.{max v u} R))
    (E : CochainComplex (ModuleCat.{max v u} (R ⧸ I)) ℤ)
    (hPprojective : ∀ M, P M → Module.Projective R M)
    (hPsum : ∀ M₁ M₂, (P M₁ ∧ P (M₁ ⊞ M₂)) ↔ (P M₁ ∧ P M₂))
    (hPsurjective : ∀ (M₁ M₂ : ModuleCat.{max v u} R) (f : M₁ ⟶ M₂),
      P M₁ → P M₂ →
      Function.Surjective
          (((ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)).map f).hom) →
        Function.Surjective f.hom)
    (hEbdd : ∃ b, E.IsStrictlyLE b)
    (hEterms : ∀ i, ∃ M, P M ∧ Nonempty
      (E.X i ≅
        (ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)).obj M))
    (hErep : Nonempty
      ((DerivedCategory.Q).obj E ≅
        D.functor.obj K))
    (hKrep : ∃ KC : CochainComplex (ModuleCat.{max v u} R) ℤ,
      (∀ i, P (KC.X i)) ∧ (∃ b, KC.IsStrictlyLE b) ∧
        Nonempty ((DerivedCategory.Q).obj KC ≅ K)) :
    ∃ PC : CochainComplex (ModuleCat.{max v u} R) ℤ,
      (∀ i, P (PC.X i)) ∧
      (∃ b, PC.IsStrictlyLE b) ∧
      Nonempty
        (((ModuleCat.extendScalars.{u, u, max v u} (Ideal.Quotient.mk I)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj PC ≅ E) ∧
      Nonempty ((DerivedCategory.Q).obj PC ≅ K) := by
  obtain ⟨PC, hPC, hb, eRed, eK, _⟩ :=
    exists_boundedAbove_lift_representing_iso I D P K E hPprojective hPsum
      hPsurjective hEbdd hEterms hErep.some hKrep
  exact ⟨PC, hPC, hb, ⟨eRed⟩, ⟨eK⟩⟩

end BoundedAboveLift

end DCAG.Perfect
