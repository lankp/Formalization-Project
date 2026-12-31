/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Vanishing/AboveTheDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Separation.DisjointCover
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.SitesAndSheaves.GlobalSections.CohomologyAtTheTerminalObject
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Profinite.Defs
public import Preliminaries.Topology.Spectral.ConstructiblyClosedStable
public import Preliminaries.Topology.Spectral.LimitGeneralizations
public import Preliminaries.Topology.Spectral.ProfiniteCharacterization
import Preliminaries.SitesAndSheaves.LocalImageSheaf

/-!
# Cohomology of a spectral space in degrees above its dimension

Let `F` be an abelian sheaf on a spectral space `X` of Krull dimension `d`. Then `H^q(X, F) = 0` for
`q > d`, by `DCAG.CohomologyVanishing.subsingleton_sheafH_above_topologicalKrullDim`, and `H^d(X, F)
⟶ H^d(U, F)` is surjective for every quasi-compact open `U`. This file proves the steps of the
induction on `d` that do not compare the cohomology of `X` with that of a subspace: the case `d =
0`, and the vanishing from the surjectivity.

## Main definitions

* `DCAG.CohomologyVanishing.IsCohomologyTransport`: every class over a quasi-compact open `U` is
  zero on `U ⊓ V` for some quasi-compact open `V` that contains the complement of `U`.

## Main results

* `DCAG.CohomologyVanishing.cohomology_subsingleton_of_isProfiniteStacks`: the cohomology of a
  profinite space is zero in positive degrees.
* `DCAG.CohomologyVanishing.cohomology_subsingleton_of_topologicalKrullDim_eq_zero`: the case
  `d = 0`.
* `DCAG.CohomologyVanishing.topologicalKrullDim_specGen_sdiff_lt`: the points that specialize to a
  constructible subset `E` and do not lie in `E` form a space of dimension less than `d`.
* `DCAG.CohomologyVanishing.cohomology_subsingleton_of_surjective_top_restrictions`: the vanishing
  above `d` follows from the surjectivity in degree `d`.
* `DCAG.CohomologyVanishing.cohomology_subsingleton_of_isCohomologyTransport`: the vanishing above
  `d` for a sheaf with the property `IsCohomologyTransport` in degree `d`.

## Implementation notes

The vanishing is proved by induction on the degree with Mayer–Vietoris sequences, since a class of
positive degree is locally zero and the quasi-compact opens are a basis closed under intersection.

## References

* [Stacks Project, Tag 0A3G](https://stacks.math.columbia.edu/tag/0A3G)
* [Stacks Project, Tag 0A3F](https://stacks.math.columbia.edu/tag/0A3F)
* [Stacks Project, Tag 0A3D](https://stacks.math.columbia.edu/tag/0A3D)
* [Stacks Project, Tag 0905](https://stacks.math.columbia.edu/tag/0905)
* [Stacks Project, Tag 08ZZ](https://stacks.math.columbia.edu/tag/08ZZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace

universe u v w w'

namespace DCAG.CohomologyVanishing

/-- The abelian group `ℤ` is projective. -/
theorem intProjective :
    Projective (AddCommGrpCat.of (ULift.{v} ℤ)) := by
  refine ⟨?_⟩
  intro E Y f e he
  let : Epi e := he
  obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective e).mp he
    (f.hom (ULift.up 1 : ULift.{v} ℤ))
  let g : ULift.{v} ℤ →+ E := uliftZMultiplesHom E y
  have h1 : e.hom (g (ULift.up 1)) = f.hom (ULift.up 1) := by
    change e.hom ((uliftZMultiplesHom E y) (ULift.up 1)) = f.hom (ULift.up 1)
    rw [uliftZMultiplesHom_apply_apply]
    rw [show AddEquiv.ulift (ULift.up 1 : ULift.{v} ℤ) = (1 : ℤ) from rfl,
      one_smul]
    exact hy
  refine ⟨AddCommGrpCat.ofHom g, ?_⟩
  apply AddCommGrpCat.Hom.ext
  ext z
  cases z with
  | up z =>
    have hz : (ULift.up z : ULift.{v} ℤ) = z • (ULift.up 1) := by ext; simp
    rw [hz, _root_.map_zsmul, _root_.map_zsmul]
    exact congrArg (fun a ↦ z • a) h1

private theorem mv_lift_compatible_pair
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type v)] [HasSheafify J AddCommGrpCat.{v}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
    (S : J.MayerVietorisSquare) (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ)
    (x₂ : F.H' n S.toSquare.X₂) (x₃ : F.H' n S.toSquare.X₃)
    (hcompat : (F.cohomologyPresheaf n).map S.toSquare.f₁₂.op x₂ =
      (F.cohomologyPresheaf n).map S.toSquare.f₁₃.op x₃) :
    ∃ x : F.H' n S.toSquare.X₄,
      (F.cohomologyPresheaf n).map S.toSquare.f₂₄.op x = x₂ ∧
      (F.cohomologyPresheaf n).map S.toSquare.f₃₄.op x = x₃ := by
  let x := (AddCommGrpCat.biprodIsoProd _ _).inv ⟨x₂, x₃⟩
  have hxker : S.fromBiprod F n x = 0 := by
    dsimp [x]
    rw [S.fromBiprod_biprodIsoProd_inv_apply]
    rw [hcompat, sub_self]
  obtain ⟨y, hfy⟩ := (ShortComplex.ab_exact_iff _).mp
    ((S.sequence_exact F n (n + 1) (by lia)).exact 0) x hxker
  have hfy' : (S.toBiprod F n).hom y = x := hfy
  refine ⟨y, ?_, ?_⟩
  · have h := congrArg (ConcreteCategory.hom
      (biprod.fst : F.H' n S.X₂ ⊞ F.H' n S.X₃ ⟶ F.H' n S.X₂)) hfy'
    dsimp [GrothendieckTopology.MayerVietorisSquare.toBiprod] at h
    rw [← ConcreteCategory.comp_apply] at h
    rw [biprod.lift_fst] at h
    simpa [x, AddCommGrpCat.biprodIsoProd_inv_comp_fst_apply] using h
  · have h := congrArg (ConcreteCategory.hom
      (biprod.snd : F.H' n S.X₂ ⊞ F.H' n S.X₃ ⟶ F.H' n S.X₃)) hfy'
    dsimp [GrothendieckTopology.MayerVietorisSquare.toBiprod] at h
    rw [← ConcreteCategory.comp_apply] at h
    rw [biprod.lift_snd] at h
    simpa [x, AddCommGrpCat.biprodIsoProd_inv_comp_snd_apply] using h

private theorem mv_zero_of_restrict_zero_of_surjective
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type v)] [HasSheafify J AddCommGrpCat.{v}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]
    (S : J.MayerVietorisSquare) (F : Sheaf J AddCommGrpCat.{v})
    (q : ℕ) (hq : 0 < q) (x : F.H' q S.toSquare.X₄)
    (hx₂ : (F.cohomologyPresheaf q).map S.toSquare.f₂₄.op x = 0)
    (hx₃ : (F.cohomologyPresheaf q).map S.toSquare.f₃₄.op x = 0)
    (hres : Function.Surjective fun y : F.H' (q - 1) S.toSquare.X₂ ↦
      (F.cohomologyPresheaf (q - 1)).map S.toSquare.f₁₂.op y) : x = 0 := by
  let hseq := S.sequence_exact F (q - 1) q (by lia)
  let T := hseq.sc 2
  have hExact := hseq.exact 2
  have hxker : T.g.hom x = 0 := by
    change S.toBiprod F q x = 0
    rw [S.toBiprod_apply, hx₂, hx₃]
    change (AddCommGrpCat.biprodIsoProd _ _).inv (0, 0) = 0
    exact map_zero _
  obtain ⟨y, hfy⟩ := (ShortComplex.ab_exact_iff _).mp hExact x hxker
  obtain ⟨z, hz⟩ := hres y
  have hfrom : S.fromBiprod F (q - 1)
      ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨z, 0⟩) = y := by
    rw [S.fromBiprod_biprodIsoProd_inv_apply]
    change ((F.cohomologyPresheaf (q - 1)).map S.toSquare.f₁₂.op).hom z -
      ((F.cohomologyPresheaf (q - 1)).map S.toSquare.f₁₃.op).hom 0 = y
    have hz' : ((F.cohomologyPresheaf (q - 1)).map S.toSquare.f₁₂.op).hom z = y := hz
    rw [hz']
    simp
  have hδ : S.δ F (q - 1) q (by lia) y = 0 := by
    rw [← hfrom]
    exact congrArg (fun f ↦ f ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨z, 0⟩))
      (S.fromBiprod_δ F (q - 1) q (by lia))
  have hfy' : T.f.hom y = S.δ F (q - 1) q (by lia) y := rfl
  rw [hfy', hδ] at hfy
  exact hfy.symm

section Profinite

variable {X : Type u} [TopologicalSpace X]

/-- An open cover of a profinite space, indexed by its points, has a finite refinement by pairwise
disjoint opens. -/
private lemma exists_disjoint_opens_refining (hX : IsProfiniteStacks X) {U : X → Opens X}
    (hU : ∀ x, x ∈ U x) :
    ∃ (n : ℕ) (V : Fin n → Opens X) (x : Fin n → X), ⊤ ≤ iSup V ∧
      Pairwise (fun i j ↦ V i ⊓ V j = ⊥) ∧ ∀ j, V j ≤ U (x j) := by
  have hOpen : TopologicalSpace.IsOpenCover U :=
    le_antisymm le_top fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩
  obtain ⟨hcompact, hT2, htd⟩ := (isProfiniteStacks_iff_compact_t2_totallyDisconnected X).mp hX
  obtain ⟨n, W, hWU, hWcov, hWdisj⟩ := hOpen.exists_finite_nonempty_disjoint_clopen_cover
  choose x hx using fun j ↦ (hWU j).2
  refine ⟨n, fun j ↦ ⟨W j, (W j).isClopen'.2⟩, x, fun y _ ↦ ?_, fun i j hij ↦ ?_, hx⟩
  · exact Opens.mem_iSup.mpr (Set.mem_iUnion.mp (hWcov (Set.mem_univ y)))
  · exact SetLike.coe_injective (congrArg (fun A : Clopens X ↦ (A : Set X))
      (le_antisymm (disjoint_iff_inf_le.mp (hWdisj hij)) bot_le))

/-- Every family of sections of an abelian sheaf over pairwise disjoint opens is compatible. -/
private lemma isCompatible_of_pairwise_inf_eq_bot (F : TopCat.Sheaf AddCommGrpCat.{w} (TopCat.of X))
    {ι : Type*} {V : ι → Opens X} (hV : Pairwise (fun i j ↦ V i ⊓ V j = ⊥))
    (s : ∀ j, ToType (F.obj.obj (op (V j)))) :
    TopCat.Presheaf.IsCompatible F.presheaf V s := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rfl
  · have : Subsingleton (F.obj.obj (op (V i ⊓ V j))) := by
      rw [hV hij]
      exact AddCommGrpCat.subsingleton_of_isZero (Sheaf.isTerminalOfBotCover F (⊥ : Opens X)
        ((Opens.mem_grothendieckTopology (T := X) (U := ⊥) (S := ⊥)).2 (by simp))).isZero
    exact Subsingleton.elim _ _

/-- The global sections functor on a profinite space preserves epimorphisms. -/
private lemma globalSections_epi_of_isProfiniteStacks
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
    (hX : IsProfiniteStacks X)
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}}
    (f : F ⟶ G) [Epi f] :
    Epi (((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{w}).obj
      (op (⊤ : Opens X))).map f) := by
  refine (AddCommGrpCat.epi_iff_surjective _).2 fun t ↦ ?_
  choose U i hi using fun x : X ↦
    (DCAG.Sites.LocalImage.epi_localSurjective (Opens.grothendieckTopology X) f).imageSieve_mem
      t x (by simp)
  obtain ⟨n, V, x, hVcov, hVdisj, hVU⟩ := exists_disjoint_opens_refining hX fun x ↦ (hi x).2
  choose a ha using fun j ↦ (hi (x j)).1
  let K := sheafCompose (Opens.grothendieckTopology X) AddCommGrpCat.uliftFunctor.{u, w}
  let F₁ : TopCat.Sheaf AddCommGrpCat.{max u w} (TopCat.of X) := K.obj F
  let G₁ : TopCat.Sheaf AddCommGrpCat.{max u w} (TopCat.of X) := K.obj G
  let f₁ : K.obj F ⟶ K.obj G := K.map f
  obtain ⟨r, hr, -⟩ := F₁.existsUnique_gluing' V ⊤ (fun j ↦ homOfLE le_top) hVcov
    (fun j ↦ F₁.obj.map (homOfLE (hVU j)).op (ULift.up (a j)))
    (isCompatible_of_pairwise_inf_eq_bot F₁ hVdisj _)
  refine ⟨r.down, congrArg ULift.down (G₁.eq_of_locally_eq' V ⊤ (fun j ↦ homOfLE le_top) hVcov
    (f₁.hom.app (op ⊤) r) (ULift.up t) fun j ↦ ?_)⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.naturality, ConcreteCategory.comp_apply, hr j,
    NatTrans.naturality_apply f₁.hom (homOfLE (hVU j)).op (ULift.up (a j)),
    show f₁.hom.app (op (U (x j))) (ULift.up (a j)) = ULift.up ((G.obj.map (i (x j)).op) t) from
      congrArg ULift.up (ha j)]
  change ULift.up ((G.obj.map (homOfLE (hVU j)).op) ((G.obj.map (i (x j)).op) t)) =
    ULift.up ((G.obj.map (homOfLE le_top).op) t)
  exact congrArg ULift.up (Functor.map_comp_apply G.obj _ _ t).symm

/-- The cohomology of an abelian sheaf on a profinite space is zero in positive degrees. -/
@[stacks 0A3F "sheaf cohomology as Ext out of the constant sheaf"]
theorem cohomology_subsingleton_of_isProfiniteStacks
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
    [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})]
    (hX : IsProfiniteStacks X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (q : ℕ) (hq : 0 < q) : Subsingleton (Sheaf.H.{w', w, u, u} F q) := by
  let P : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w} :=
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}).obj
    (AddCommGrpCat.of (ULift.{w} ℤ))
  let E : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} :=
    (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{w}).obj
      (op (⊤ : Opens X))
  let adj := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{w}
    (Limits.isTerminalTop : Limits.IsTerminal (⊤ : Opens X))
  let : E.PreservesEpimorphisms :=
    ⟨fun f _ ↦ globalSections_epi_of_isProfiniteStacks hX f⟩
  let : Projective P := adj.map_projective _ intProjective
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : q ≠ 0)
  exact subsingleton_of_forall_eq 0 (fun x ↦ Abelian.Ext.eq_zero_of_projective x)

end Profinite

variable {X : Type u} [TopologicalSpace X] [SpectralSpace X]

omit [SpectralSpace X] in
/-- The cohomology of an abelian sheaf over the empty open is zero in every degree. -/
theorem cohomologyPresheaf_bot_subsingleton
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (F.H' n (⊥ : Opens X)) := by
  let J := Opens.grothendieckTopology X
  let P := DCAG.Cohomology.Locality.freeYonedaSheaf (J := J) (⊥ : Opens X)
  have hbot : (⊥ : Sieve (⊥ : Opens X)) ∈ J (⊥ : Opens X) :=
    (Opens.mem_grothendieckTopology (T := X) (U := ⊥) (S := ⊥)).2 (by simp)
  have hsections (G : Sheaf J AddCommGrpCat.{u}) :
      Subsingleton (G.obj.obj (op (⊥ : Opens X))) := by
    exact AddCommGrpCat.subsingleton_of_isZero
      (Sheaf.isTerminalOfBotCover G (⊥ : Opens X) hbot).isZero
  let rep (G : Sheaf J AddCommGrpCat.{u}) :
      (P ⟶ G) ≃ G.obj.obj (op (⊥ : Opens X)) :=
    (sheafificationAdjunction J AddCommGrpCat).homEquiv _ _ |>.trans
      (DCAG.Cohomology.Locality.repEquiv (⊥ : Opens X) G.obj)
  have hPinit : IsInitial P := by
    letI : ∀ G : Sheaf J AddCommGrpCat.{u}, Unique (P ⟶ G) := fun G ↦
      { default := (rep G).symm 0
        uniq := fun f ↦ (rep G).injective ((hsections G).elim _ _) }
    exact IsInitial.ofUnique P
  let hP : IsZero P := hPinit.isZero
  change Subsingleton (Abelian.Ext.{w'} P F n)
  cases n with
  | zero =>
    let : Subsingleton (P ⟶ F) := ⟨fun f g ↦ hP.eq_of_src f g⟩
    exact (Equiv.subsingleton_congr Abelian.Ext.addEquiv₀.toEquiv).2 inferInstance
  | succ n =>
    let : Projective P := hP.projective
    exact subsingleton_of_forall_eq 0 (fun ξ ↦ Abelian.Ext.eq_zero_of_projective ξ)

private lemma specialization_eq_of_krullDim_zero (hX : topologicalKrullDim X = 0)
    {x y : X} (hxy : x ⤳ y) : x = y := by
  have hdim : topologicalKrullDim X ≤ (0 : WithBot ℕ∞) := by rw [hX]
  have hmax : ∀ Z : IrreducibleCloseds X, IsMax Z := by
    exact (Order.krullDim_nonpos_iff_forall_isMax).mp
      (by simpa only [topologicalKrullDim] using hdim)
  have hle : (⟨closure ({y} : Set X), isIrreducible_singleton.closure,
      isClosed_closure⟩ : IrreducibleCloseds X) ≤
      ⟨closure ({x} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩ := by
    exact closure_minimal (Set.singleton_subset_iff.mpr hxy.mem_closure) isClosed_closure
  have heq : closure ({x} : Set X) = closure ({y} : Set X) := by
    apply Set.Subset.antisymm
    · exact hmax ⟨closure ({y} : Set X), isIrreducible_singleton.closure,
        isClosed_closure⟩ hle
    · exact hle
  apply Inseparable.eq
  rw [inseparable_iff_mem_closure]
  constructor
  · simpa only [heq] using
      (show x ∈ closure ({x} : Set X) from subset_closure (Set.mem_singleton x))
  · exact hxy.mem_closure

private lemma qcOpen_isClosed_of_krullDim_zero (hX : topologicalKrullDim X = 0)
    {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) : IsClosed U := by
  apply isClosed_of_isClosed_constructibleTopology_of_stableUnderSpecialization
  · exact hUc.isClopen_constructibleTopology_of_isOpen hUo |>.1
  · intro x y hxy hx
    rw [specialization_eq_of_krullDim_zero hX hxy] at hx
    exact hx

/-- A spectral space of Krull dimension zero is profinite. -/
theorem isProfiniteStacks_of_topologicalKrullDim_eq_zero
    (hX : topologicalKrullDim X = 0) :
    IsProfiniteStacks X := by
  have hT2 : T2Space X := t2Space_of_qcOpen_isClosed fun U hUo hUc ↦
    qcOpen_isClosed_of_krullDim_zero hX hUo hUc
  have := totallySeparatedSpace_of_isClosed_of_isCompact fun U (hUo : IsOpen U) hUc ↦
    qcOpen_isClosed_of_krullDim_zero hX hUo hUc
  exact (isProfiniteStacks_iff_compact_t2_totallyDisconnected X).2
    ⟨inferInstance, hT2, inferInstance⟩

/-- If `a` specializes to `b` and `a ≠ b`, then the closure of `b` is strictly contained in the
closure of `a`. -/
private lemma irreducibleCloseds_closure_lt_of_specializes {a b : X} (h : a ⤳ b) (hne : a ≠ b) :
    (⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩ : IrreducibleCloseds X) <
      ⟨closure {a}, isIrreducible_singleton.closure, isClosed_closure⟩ := by
  refine lt_of_le_of_ne ?_ fun heq ↦ hne ?_
  · exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h))
      isClosed_closure
  · have hcl : closure ({b} : Set X) = closure {a} :=
      congrArg (fun c : IrreducibleCloseds X ↦ c.carrier) heq
    refine (h.antisymm ?_).eq
    rw [specializes_iff_mem_closure, hcl]
    exact subset_closure rfl

omit [SpectralSpace X] in
/-- A chain of `n + 2` irreducible closed subsets shows that the dimension is greater than `n`. -/
private lemma lt_of_irreducibleCloseds_chain {n d : ℕ} (hd : topologicalKrullDim X = d)
    (z : Fin (n + 1) → IrreducibleCloseds X) (c : IrreducibleCloseds X) (hc : c < z 0)
    (hz : ∀ i : Fin n, z i.castSucc < z i.succ) : n < d := by
  let q : LTSeries (IrreducibleCloseds X) := ⟨n + 1, Fin.cons c z, fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hc
    · simpa using hz j⟩
  have hq : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    Order.LTSeries.length_le_krullDim q
  rw [hd] at hq
  exact_mod_cast hq

private lemma chainInGeneralizationDifference_lt (d : ℕ)
    (hd : topologicalKrullDim X = d) (E : Set X) (hE : Topology.IsConstructible E)
    (p : LTSeries (IrreducibleCloseds (↑(SpectralSubset.generalizationsOf E \ E)))) :
    p.length < d := by
  let W := SpectralSubset.generalizationsOf E \ E
  have : SpectralSpace W := SpectralSubset.spectralSpace_generalizationsOf_sdiff hE
  let y : Fin (p.length + 1) → W := fun i ↦ (p.toFun i).isIrreducible'.genericPoint
  have hy : ∀ i, IsGenericPoint (y i) (p.toFun i).carrier :=
    fun i ↦ (p.toFun i).isIrreducible'.isGenericPoint_genericPoint (p.toFun i).isClosed'
  have hs := Topology.specializes_succ_castSucc_of_isGenericPoint p y hy
  obtain ⟨e, heE, hye⟩ := (y 0).property.1
  have hne : (y 0).val ≠ e := fun h ↦ (y 0).property.2 (h ▸ heE)
  refine lt_of_irreducibleCloseds_chain hd
    (fun i ↦ ⟨closure {(y i).val}, isIrreducible_singleton.closure, isClosed_closure⟩)
    ⟨closure {e}, isIrreducible_singleton.closure, isClosed_closure⟩
    (irreducibleCloseds_closure_lt_of_specializes hye hne) fun i ↦ ?_
  refine irreducibleCloseds_closure_lt_of_specializes ((hs i).map continuous_subtype_val)
    fun hxy ↦ ?_
  have hcar : (p.toFun i.castSucc).carrier = (p.toFun i.succ).carrier := by
    rw [← hy i.castSucc, ← hy i.succ, Subtype.ext hxy.symm]
  exact (ne_of_lt (p.step i)) (IrreducibleCloseds.ext hcar)

/-- Let `X` be a spectral space of Krull dimension `d` and `E` a constructible subset. The points of
`X` that specialize to a point of `E` and do not lie in `E` form a space of dimension less than
`d`. -/
theorem topologicalKrullDim_specGen_sdiff_lt (d : ℕ)
    (hd : topologicalKrullDim X = d) (E : Set X) (hE : Topology.IsConstructible E) :
    topologicalKrullDim (↑(SpectralSubset.generalizationsOf E \ E)) < d := by
  let W := SpectralSubset.generalizationsOf E \ E
  let : SpectralSpace W := SpectralSubset.spectralSpace_generalizationsOf_sdiff hE
  by_cases hd0 : d = 0
  · subst d
    have hW : IsEmpty W := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨e, he, hxe⟩ := x.property.1
      exact absurd (lt_of_irreducibleCloseds_chain hd
        (fun _ : Fin 1 ↦ ⟨closure {x.val}, isIrreducible_singleton.closure, isClosed_closure⟩)
        ⟨closure {e}, isIrreducible_singleton.closure, isClosed_closure⟩
        (irreducibleCloseds_closure_lt_of_specializes hxe fun h ↦ x.property.2 (h ▸ he))
        fun i ↦ i.elim0) (lt_irrefl 0)
    have hdimW : topologicalKrullDim W = ⊥ :=
      (topologicalKrullDim_eq_bot_iff_isEmpty W).2 hW
    rw [hdimW]
    exact WithBot.bot_lt_coe 0
  · have hle : topologicalKrullDim W ≤ (d - 1 : ℕ) := by
      unfold topologicalKrullDim
      apply iSup_le
      intro p
      have hp := chainInGeneralizationDifference_lt d hd E hE p
      exact_mod_cast (Nat.le_pred_of_lt hp)
    have hp : (d - 1 : ℕ) < d := Nat.sub_one_lt hd0
    exact lt_of_le_of_lt hle (by exact_mod_cast hp)

/-- A finite intersection of quasi-compact opens of a spectral space is quasi-compact. -/
private lemma isCompact_finset_inf {ι : Type*} (t : Finset ι) {A : ι → Opens X}
    (hA : ∀ i, IsCompact (A i : Set X)) : IsCompact ((t.inf A : Opens X) : Set X) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isCompact_univ
  | insert i t _ ih =>
    rw [Finset.inf_insert]
    exact QuasiSeparatedSpace.inter_isCompact _ _ (A i).isOpen (hA i) (t.inf A).isOpen ih

/-- If a point `y` of an open `U` does not specialize to a point outside `U`, there is a
quasi-compact open that contains the complement of `U` and not `y`. -/
private lemma exists_isCompact_compl_subset_notMem (U : Opens X) {y : X}
    (hy : y ∉ SpectralSubset.generalizationsOf (U : Set X)ᶜ) :
    ∃ A : Opens X, IsCompact (A : Set X) ∧ (U : Set X)ᶜ ⊆ A ∧ y ∉ A := by
  have hUy : (U : Set X)ᶜ ⊆ (closure ({y} : Set X))ᶜ := fun e he hye ↦
    hy ⟨e, he, specializes_iff_mem_closure.mpr hye⟩
  obtain ⟨A, hAc, hAo, hUA, hAy⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    U.isOpen.isClosed_compl.isCompact isClosed_closure.isOpen_compl hUy
  exact ⟨⟨A, hAo⟩, hAc, hUA, fun h ↦ hAy h (subset_closure rfl)⟩

/-- Let `U` and `V` be quasi-compact opens of a spectral space `X` such that `V` contains every
point of `U` that specializes to a point outside `U`. Then there is a quasi-compact open `O` with
`U ⊔ O = ⊤` and `U ⊓ O ≤ V`. -/
theorem exists_isCompact_sup_eq_top_inf_le
    (U V : Opens X) (hU : IsCompact (U : Set X))
    (hV : IsCompact (V : Set X))
    (hWV : SpectralSubset.generalizationsOf (U : Set X)ᶜ \ (U : Set X)ᶜ ⊆ V) :
    ∃ O : Opens X, IsCompact (O : Set X) ∧ U ⊔ O = ⊤ ∧ U ⊓ O ≤ V := by
  classical
  let B : Set X := (U : Set X) \ V
  have hBc : @IsCompact X (constructibleTopology X) B :=
    (Topology.IsConstructible.isClosed_constructibleTopology
      ((hU.isConstructible U.isOpen).sdiff
        (hV.isConstructible V.isOpen))).isCompact_constructibleTopology
  choose A hAc hUA hyA using fun y : B ↦ exists_isCompact_compl_subset_notMem U (y := y.val)
    fun h ↦ y.property.2 (hWV ⟨h, fun h' ↦ h' y.property.1⟩)
  obtain ⟨t, ht⟩ := @IsCompact.elim_finite_subcover X (constructibleTopology X)
    B B hBc (fun y : B ↦ (A y : Set X)ᶜ)
    (fun y ↦ ((hAc y).isClopen_constructibleTopology_of_isOpen (A y).isOpen).1.isOpen_compl)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyA ⟨y, hy⟩⟩)
  have hO (x : X) : x ∈ t.inf A ↔ ∀ y ∈ t, x ∈ A y := by
    simp [← SetLike.mem_coe, Opens.coe_finset_inf]
  refine ⟨t.inf A, isCompact_finset_inf t hAc, ?_, fun x hx ↦ ?_⟩
  · ext x
    exact iff_true_intro (or_iff_not_imp_left.mpr fun hx ↦ (hO x).mpr fun y _ ↦ hUA y hx)
  · by_contra hxV
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht ⟨hx.1, hxV⟩)
    exact hxy ((hO x).mp hx.2 y hy)

omit [SpectralSpace X] in
/-- A section with zero restriction to an open has zero restriction to every smaller open. -/
theorem map_homOfLE_eq_zero_of_le (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{w}) {U W O : Opens X}
    (hWU : W ≤ U) (hOW : O ≤ W) (hOU : O ≤ U) {x : P.obj (op U)}
    (hx : P.map (homOfLE hWU).op x = 0) : P.map (homOfLE hOU).op x = 0 := by
  rw [show (homOfLE hOU).op = (homOfLE hWU).op ≫ (homOfLE hOW).op from Subsingleton.elim _ _,
    Functor.map_comp_apply, hx, map_zero]

section LocallyZero

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- A class of positive degree is zero on quasi-compact open neighbourhoods. -/
private lemma exists_isCompact_map_eq_zero {n : ℕ} (hn : 0 < n) {U : Opens X}
    (x : (F.cohomologyPresheaf n).obj (op U)) (y : U) :
    ∃ (V : Opens X) (_ : IsCompact (V : Set X)) (_ : y.val ∈ V) (hVU : V ≤ U),
      (F.cohomologyPresheaf n).map (homOfLE hVU).op x = 0 := by
  obtain ⟨S, hS⟩ := DCAG.Cohomology.Locality.cohomologyPresheaf_locally_zero F n hn U x
  obtain ⟨A, f, hf, hy⟩ := S.property y.val y.property
  obtain ⟨V, hVc, hVo, hyV, hVA⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    isCompact_singleton A.isOpen (Set.singleton_subset_iff.mpr hy)
  exact ⟨⟨V, hVo⟩, hVc, hyV rfl, hVA.trans (leOfHom f),
    map_homOfLE_eq_zero_of_le (F.cohomologyPresheaf n) (leOfHom f) hVA _ (hS ⟨A, f, hf⟩)⟩

omit [SpectralSpace X] in
/-- A class of degree `n` on a union of two opens that is zero on both is zero if the restriction
from one of them to the intersection is surjective in degree `n - 1`. -/
private lemma map_sup_eq_zero {n : ℕ} (hn : 0 < n) {A B U : Opens X}
    (hres : Function.Surjective
      ((F.cohomologyPresheaf (n - 1)).map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op))
    {x : (F.cohomologyPresheaf n).obj (op U)} (h : A ⊔ B ≤ U)
    (hA : (F.cohomologyPresheaf n).map (homOfLE (le_sup_left.trans h)).op x = 0)
    (hB : (F.cohomologyPresheaf n).map (homOfLE (le_sup_right.trans h)).op x = 0) :
    (F.cohomologyPresheaf n).map (homOfLE h).op x = 0 := by
  refine mv_zero_of_restrict_zero_of_surjective (Opens.grothendieckTopology X)
    (Opens.mayerVietorisSquare A B) F n hn _ ?_ ?_ hres
  · refine (Functor.map_comp_apply (F.cohomologyPresheaf n) _ _ x).symm.trans ?_
    exact hA
  · refine (Functor.map_comp_apply (F.cohomologyPresheaf n) _ _ x).symm.trans ?_
    exact hB

/-- A class of positive degree over a quasi-compact open is zero if the restrictions between
quasi-compact opens are surjective in the degree below. -/
private lemma cohomology_eq_zero_of_surjective_restrictions (n : ℕ) (hn : 0 < n)
    (hres : ∀ (A B : Opens X), IsCompact (A : Set X) → IsCompact (B : Set X) →
      ∀ h : B ≤ A, Function.Surjective
        ((F.cohomologyPresheaf (n - 1)).map (homOfLE h).op))
    (U : Opens X) (hU : IsCompact (U : Set X))
    (x : (F.cohomologyPresheaf n).obj (op U)) : x = 0 := by
  classical
  choose V hVc hyV hVU hxV using exists_isCompact_map_eq_zero F hn x
  have hfin (t : Finset U) : IsCompact ((t.sup V : Opens X) : Set X) ∧
      ∀ h : t.sup V ≤ U, (F.cohomologyPresheaf n).map (homOfLE h).op x = 0 := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨by simp, fun h ↦ @Subsingleton.elim (F.H' n (⊥ : Opens X))
        (cohomologyPresheaf_bot_subsingleton F n) _ _⟩
    | insert y t _ ih =>
      rw [Finset.sup_insert]
      exact ⟨(hVc y).union ih.1, fun h ↦ map_sup_eq_zero F hn
        (hres _ _ (hVc y) (QuasiSeparatedSpace.inter_isCompact _ _ (V y).isOpen (hVc y)
          (t.sup V).isOpen ih.1) inf_le_left) h (hxV y) (ih.2 (le_sup_right.trans h))⟩
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover (fun y : U ↦ (V y : Set X))
    (fun y ↦ (V y).isOpen) (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩)
  have heq : U = t.sup V := le_antisymm (fun y hy ↦ by
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact (Finset.le_sup hz : V z ≤ t.sup V) hyz) (Finset.sup_le fun y _ ↦ hVU y)
  have h := map_homOfLE_eq_zero_of_le (F.cohomologyPresheaf n) heq.ge heq.le le_rfl
    ((hfin t).2 heq.ge)
  simpa using h

end LocallyZero

/-- Let `F` be an abelian sheaf on a spectral space `X` such that `H^d(X, F) ⟶ H^d(U, F)` is
surjective for every quasi-compact open `U`. Then `H^q(U, F) = 0` for every quasi-compact open `U`
and every `q > d`. This is a step in the proof of [Stacks, Tag 0A3G]. -/
theorem cohomology_subsingleton_of_surjective_top_restrictions
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (d : ℕ)
    (hres : ∀ (U : Opens X), IsCompact (U : Set X) → Function.Surjective
      ((F.cohomologyPresheaf d).map (homOfLE (show U ≤ ⊤ from le_top)).op))
    (q : ℕ) (hq : d < q) (U : Opens X) (hU : IsCompact (U : Set X)) :
    Subsingleton ((F.cohomologyPresheaf q).obj (op U)) := by
  induction q using Nat.strong_induction_on generalizing U with
  | h q ih =>
    apply subsingleton_of_forall_eq 0
    intro x
    apply cohomology_eq_zero_of_surjective_restrictions F q (by lia) _ U hU x
    intro A B hAc hBc hBA
    by_cases heq : q - 1 = d
    · rw [heq]
      intro y
      obtain ⟨z, hz⟩ := hres B hBc y
      refine ⟨(F.cohomologyPresheaf d).map (homOfLE (show A ≤ ⊤ from le_top)).op z, ?_⟩
      rw [← Functor.map_comp_apply, ← op_comp]
      exact hz
    · have := ih (q - 1) (by lia) (by lia) B hBc
      intro y
      exact ⟨0, Subsingleton.elim _ _⟩

/-- The cohomology of an abelian sheaf on a spectral space of Krull dimension zero is zero in
positive degrees. -/
@[stacks 0A3G "clause (1) for dimension zero"]
theorem cohomology_subsingleton_of_topologicalKrullDim_eq_zero
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
    [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (q : ℕ) (hX : topologicalKrullDim X = ((0 : ℕ) : WithBot ℕ∞)) (hq : 0 < q) :
    Subsingleton (Sheaf.H.{w', w, u, u} F q) :=
  cohomology_subsingleton_of_isProfiniteStacks
    (isProfiniteStacks_of_topologicalKrullDim_eq_zero (by exact_mod_cast hX)) F q hq

/-! ### The property `IsCohomologyTransport` -/

section Transport

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- Every class in `H^d(U, F)` over a quasi-compact open `U` is zero on `U ⊓ V` for some
quasi-compact open `V` that contains the complement of `U`. -/
def IsCohomologyTransport (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (d : ℕ) : Prop :=
  ∀ U : Opens X, IsCompact (U : Set X) → ∀ ξ : (F.cohomologyPresheaf d).obj (op U),
    ∃ V : Opens X, IsCompact (V : Set X) ∧ (U : Set X)ᶜ ⊆ (V : Set X) ∧
      (F.cohomologyPresheaf d).map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op ξ = 0

omit [SpectralSpace X] in
/-- If `F` has the property `IsCohomologyTransport` in degree `d`, then `H^d(X, F) ⟶ H^d(U, F)` is
surjective for every quasi-compact open `U`. -/
theorem surjective_cohomologyPresheaf_map_top_of_isCohomologyTransport
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (d : ℕ)
    (htr : IsCohomologyTransport F d) (U : Opens X) (hU : IsCompact (U : Set X)) :
    Function.Surjective
      ((F.cohomologyPresheaf d).map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  intro ξ
  obtain ⟨V, hVc, hUV, hξ⟩ := htr U hU ξ
  have htop : (⊤ : Opens X) = U ⊔ V := by
    refine le_antisymm (fun x _ ↦ ?_) le_top
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · exact Or.inr (hUV hx)
  let sq : Square (Opens X) := {
    X₁ := U ⊓ V
    X₂ := U
    X₃ := V
    X₄ := ⊤
    f₁₂ := homOfLE inf_le_left
    f₁₃ := homOfLE inf_le_right
    f₂₄ := homOfLE le_top
    f₃₄ := homOfLE le_top
    fac := Subsingleton.elim _ _ }
  let T := Opens.mayerVietorisSquare' sq htop rfl
  have hcompat : (F.cohomologyPresheaf d).map T.toSquare.f₁₂.op ξ =
      (F.cohomologyPresheaf d).map T.toSquare.f₁₃.op 0 := by
    rw [map_zero]
    exact hξ
  obtain ⟨x, hx₂, -⟩ :=
    mv_lift_compatible_pair (Opens.grothendieckTopology X) T F d ξ 0 hcompat
  exact ⟨x, hx₂⟩

/-- If `F` has the property `IsCohomologyTransport` in degree `d`, then `H^q(U, F) = 0` for every
quasi-compact open `U` and every `q > d`. -/
theorem cohomology_subsingleton_of_isCohomologyTransport
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (d : ℕ)
    (htr : IsCohomologyTransport F d) (q : ℕ) (hq : d < q) (U : Opens X)
    (hU : IsCompact (U : Set X)) :
    Subsingleton ((F.cohomologyPresheaf q).obj (op U)) :=
  cohomology_subsingleton_of_surjective_top_restrictions F d
    (fun V hV ↦
      surjective_cohomologyPresheaf_map_top_of_isCohomologyTransport F d htr V hV) q hq U hU

/-- If `F` has the property `IsCohomologyTransport` in degree `d`, then `H^q(X, F) = 0` for every
`q > d`. -/
theorem subsingleton_sheafH_of_isCohomologyTransport
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (d : ℕ)
    (htr : IsCohomologyTransport F d) (q : ℕ) (hq : d < q) :
    Subsingleton (Sheaf.H.{u, u, u, u} F q) := by
  refine (DCAG.Cohomology.TerminalCohomology.subsingleton_H_iff_subsingleton_H'_top
    F q).2 ?_
  refine cohomology_subsingleton_of_isCohomologyTransport F d htr q hq ⊤ ?_
  simpa using isCompact_univ (X := X)

end Transport

end DCAG.CohomologyVanishing
