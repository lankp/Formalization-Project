/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Locality/CohomologyVanishesLocally.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Locality of cohomology

A cohomology class of positive degree on a sheaf of `O_X`-modules vanishes after restriction to
the members of a suitable open covering.

Throughout, `X` is a ringed space, i.e. a topological space equipped with a sheaf of
commutative unital rings `O_X`, and `Mod(O_X)` denotes the abelian category of sheaves of
`O_X`-modules, which has enough injectives.

## Main definitions

* `secF R U`: the global-sections-over-`U` functor `Mod(O_X) ⥤ AddCommGrpCat`.
* `Hgroup R U n F`: the cohomology `Hⁿ(U, F)`, obtained by choosing an injective resolution
  `0 → F → I^•` in `Mod(O_X)` and taking `Hⁿ(Γ(U, I^•))`; equivalently the `n`-th right derived
  functor of `secF R U` applied to `F`.  This is independent of the resolution up to canonical
  isomorphism.
* `Hrestrict R h n F`: for `U ≤ V`, the restriction map `Hⁿ(V, F) → Hⁿ(U, F)` induced by the
  restriction maps of the resolution, functorial in `F` and independent of the resolution.

## Implementation notes

- A "ringed space" is encoded directly by its structure sheaf, a `RingCat`-valued sheaf
  `R : Sheaf (Opens.grothendieckTopology X) RingCat` on the topological space `X`. This is exactly
  the data consumed by Mathlib's `SheafOfModules R`, the abelian category
  $\mathit{Mod}(\mathcal{O}_X)$.
- `H^n(U, \mathcal{F})` is realized as the $n$-th right derived functor (`Functor.rightDerived`) of
  the global-sections-over-$U$ functor `secF R U : SheafOfModules R ⥤ AddCommGrpCat`, which is
  `SheafOfModules.toSheaf R` (forget to abelian-group sheaves) followed by evaluation at `U`. This
  computes cohomology via injective resolutions, matching Definition 1, since right derived
  functors are defined through injective resolutions and are independent of the chosen resolution.
- The restriction map (Definition 2) is obtained functorially: `sheafSections` is a functor in the
  open `U`, so `U ≤ V` induces a natural transformation `secF R V ⟶ secF R U`, and
  `NatTrans.rightDerived` transports it to `H^n(V, F) ⟶ H^n(U, F)`.
- We assume the standard hypotheses making `SheafOfModules R` an abelian category with enough
  injectives (`HasSheafify`, `WEqualsLocallyBijective`, `EnoughInjectives`), reflecting the fact
  that `Mod(O_X)` has enough injectives.

## References

* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
-/

open CategoryTheory Opposite TopologicalSpace

universe u

variable {X : Type u} [TopologicalSpace X]
-- The structure sheaf `O_X` of the ringed space, encoded as a `RingCat`-valued sheaf.
variable (R : Sheaf (Opens.grothendieckTopology X) RingCat)
-- Standard hypotheses ensuring `Mod(O_X) = SheafOfModules R` is abelian with enough injectives.
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]
variable [EnoughInjectives (SheafOfModules R)]

-- Main Definition(s)

/-- The global-sections-over-`U` functor evaluated on abelian-group sheaves is additive. -/
instance secAdditive (U : Opens X) :
    ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat).obj (op U)).Additive :=
  inferInstanceAs (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat
    ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (op U)).Additive

/-- The global-sections functor $\Gamma(U, -) : \mathit{Mod}(\mathcal{O}_X) \to \mathrm{Ab}$,
factored as the forgetful functor to abelian-group sheaves followed by evaluation at `U`. -/
@[ega "0 12.1.1" "partial", sga "4½ Arcata 1.6.5" "special case"]
noncomputable abbrev secF (U : Opens X) : SheafOfModules R ⥤ AddCommGrpCat :=
  SheafOfModules.toSheaf R ⋙ (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat).obj (op U)

/-- The global-sections functor `secF R U` is additive. -/
instance secFAdditive (U : Opens X) : (secF R U).Additive := by
  unfold secF; infer_instance

/-- Cohomology functor `H^n(U, -) : Mod(O_X) ⥤ Ab`, the `n`-th right derived functor of
$\Gamma(U, -)$ (Definition 1). Right derived functors are computed via injective resolutions and
are independent of the chosen resolution. -/
@[ega "0 12.1.1", sga "4 V 2.4.1" "special case", sga "4½ Cycle 1.1.3" "special case"]
noncomputable abbrev Hfunctor (U : Opens X) (n : ℕ) : SheafOfModules R ⥤ AddCommGrpCat :=
  (secF R U).rightDerived n

/-- The cohomology group `H^n(U, F)`. -/
@[ega "0 12.1.1",
  sga "3 III 4.5" "R¹Γ(Y₀",
  sga "4 V 2.4.1" "special case",
  sga "4½ Cycle 1.1.3" "special case"]
noncomputable abbrev Hgroup (U : Opens X) (n : ℕ) (F : SheafOfModules R) : AddCommGrpCat :=
  (Hfunctor R U n).obj F

/-- The restriction natural transformation `Γ(V, -) ⟶ Γ(U, -)` for `U ≤ V`, induced by the
functoriality of `sheafSections` in the open. -/
noncomputable def secRestrict {U V : Opens X} (h : U ≤ V) : secF R V ⟶ secF R U :=
  Functor.whiskerLeft (SheafOfModules.toSheaf R)
    ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat).map (homOfLE h).op)

/-- Restriction on cohomology functors `H^n(V, -) ⟶ H^n(U, -)` for `U ≤ V`. -/
noncomputable def HrestrictNT {U V : Opens X} (h : U ≤ V) (n : ℕ) :
    Hfunctor R V n ⟶ Hfunctor R U n :=
  NatTrans.rightDerived (secRestrict R h) n

/-- The restriction map on cohomology groups `H^n(V, F) ⟶ H^n(U, F)` (Definition 2). -/
noncomputable def Hrestrict {U V : Opens X} (h : U ≤ V) (n : ℕ) (F : SheafOfModules R) :
    Hgroup R V n F ⟶ Hgroup R U n F :=
  (HrestrictNT R h n).app F

-- Auxiliary lemmas for the proof of Tag 01E3

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat] in
/-- **Cover extraction from a covering sieve.**
A sieve `S` on an open `U` of a topological space is a covering sieve for
`Opens.grothendieckTopology`
exactly when every point of `U` lies in some open `V` with an arrow `V ⟶ U` (i.e. `V ≤ U`)
belonging to
`S`. From such a covering sieve we extract a genuine open cover indexed by the arrows of `S`: the
index
type is `Σ V, {f : V ⟶ U // S f}`, the cover sends such a datum to its source `V`, and `hle` is `V
≤ U`.
The supremum equals `U` because: each member is `≤ U` (so `⨆ ≤ U`), and conversely every point of
`U`
is in some member by the covering property (so `U ≤ ⨆`); conclude by `le_antisymm`.
-/
@[sga "4½ Arcata 1.1" "necessary direction", sga "4½ Arcata 1.6.4" "partial"]
lemma exists_opens_cover_of_mem_grothendieckTopology
    (U : Opens X) (S : Sieve U) (hS : S ∈ Opens.grothendieckTopology X U) :
    ∃ (I : Type u) (cover : I → Opens X) (hle : ∀ i, cover i ≤ U)
      (_ : ∀ i, S.arrows (homOfLE (hle i))),
      (⨆ i, cover i) = U := by
  refine ⟨Σ V : Opens X, {f : V ⟶ U // S.arrows f},
    fun i => i.1, fun i => leOfHom i.2.1, fun i => ?_, ?_⟩
  · -- need S.arrows (homOfLE (leOfHom i.2.1)) ; homOfLE (leOfHom f) = f by subsingleton
    have : homOfLE (leOfHom i.2.1) = i.2.1 := Subsingleton.elim _ _
    rw [this]
    exact i.2.2
  · -- supremum = U
    refine le_antisymm (iSup_le fun i => leOfHom i.2.1) fun x hx => ?_
    obtain ⟨V, f, hf, hxV⟩ := hS x hx
    exact Opens.mem_iSup.2 ⟨⟨V, f, hf⟩, hxV⟩

/- **`toSheaf` of an injective resolution is exact in positive degree (as sheaves of abelian
groups).**
The forgetful functor `SheafOfModules.toSheaf R : Mod(O_X) ⥤ Sheaf(Ab)` is exact (it is the
composite
of forgetting module structure and the inclusion into presheaves, reflecting/forgetting along exact
functors; in particular it preserves exactness of short complexes). An injective resolution `I` of
`F`
has `I.cocomplex` exact at every degree `k + 1` (`InjectiveResolution.cocomplex_exactAt_succ`).
Applying
the exact functor `toSheaf R` degreewise preserves this exactness, so the complex of sheaves of
abelian
groups `(toSheaf R).mapHomologicalComplex |>.obj I.cocomplex` is exact at degree `k + 1`.
-/

/-- **Sheafification `presheafToSheaf` preserves finite colimits (clean).**
`presheafToSheaf J Ab` is the left adjoint of `sheafificationAdjunction`, hence preserves all
colimits;
this is recorded here as a clean (`sorryAx`-free) instance via `leftAdjoint_preservesColimits`,
which
takes priority over any stubbed colimit-preservation instance in scope. -/
noncomputable instance presheafToSheafPFC :
    Limits.PreservesFiniteColimits
      (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat) :=
  ⟨fun _ _ _ =>
    ((sheafificationAdjunction (Opens.grothendieckTopology X)
      AddCommGrpCat).leftAdjoint_preservesColimits).preservesColimitsOfShape⟩

/-- **Diagram-shifting transfer for colimit preservation.**
If `G` preserves the colimit of `E` and `G ⋙ F` preserves the colimit of `E`, then `F` preserves
the colimit of `E ⋙ G`. (The colimit cocone of `E ⋙ G` is `G.mapCocone (colimit.cocone E)`, a
colimit since `G` preserves it; `F` maps it to `(G ⋙ F).mapCocone (colimit.cocone E)`, a colimit
since `G ⋙ F` preserves it.) -/
theorem preservesColim_comp_transfer {A B Dc : Type _} [Category A] [Category B] [Category Dc]
    {K : Type _} [Category K] (E : K ⥤ A) (G : A ⥤ B) (F : B ⥤ Dc)
    (hG : Limits.PreservesColimit E G) (hGF : Limits.PreservesColimit E (G ⋙ F))
    (hE : Limits.HasColimit E) :
    Limits.PreservesColimit (E ⋙ G) F :=
  Limits.preservesColimit_of_preserves_colimit_cocone
    (Limits.isColimitOfPreserves G (Limits.colimit.isColimit E))
    (Limits.isColimitOfPreserves (G ⋙ F) (Limits.colimit.isColimit E))

/-- **`SheafOfModules.toSheaf R` preserves finite colimits.**
Both `SheafOfModules R` and `Sheaf J Ab` compute colimits by sheafifying the underlying presheaf
colimit, and `toSheaf` commutes with this. Concretely, write
`Lsh = PresheafOfModules.sheafification` (a left adjoint, hence preserves all colimits) and
`Gsh = forget R ⋙ restrictScalars`. The counit of `PresheafOfModules.sheafificationAdjunction` is
an isomorphism, so `Gsh ⋙ Lsh ≅ 𝟭`. Moreover
`Lsh ⋙ toSheaf R ≅ toPresheaf R.obj ⋙ presheafToSheaf J Ab` (`sheafificationCompToSheaf`), and the
right-hand composite preserves finite colimits because `toPresheaf` does and `presheafToSheaf` does
(as the left adjoint of `sheafificationAdjunction`). Given a finite diagram `D`, the transfer lemma
applied to `E := D ⋙ Gsh`, `G := Lsh`, `F := toSheaf R` shows `toSheaf R` preserves the colimit of
`(D ⋙ Gsh) ⋙ Lsh ≅ D`. -/
noncomputable instance toSheafPFC : Limits.PreservesFiniteColimits (SheafOfModules.toSheaf R) := by
  refine ⟨fun K _ _ => ?_⟩
  set Lsh : PresheafOfModules R.obj ⥤ SheafOfModules R :=
    PresheafOfModules.sheafification (𝟙 R.obj)
  set Gsh : SheafOfModules R ⥤ PresheafOfModules R.obj :=
    SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  -- `Lsh` preserves colimits of shape `K` (it is a left adjoint).
  have lshPres : Limits.PreservesColimitsOfShape K Lsh :=
    ((PresheafOfModules.sheafificationAdjunction
      (𝟙 R.obj)).leftAdjoint_preservesColimits).preservesColimitsOfShape
  -- `Lsh ⋙ toSheaf R` preserves colimits of shape `K`, built from clean pieces.
  have compPres : Limits.PreservesColimitsOfShape K (Lsh ⋙ SheafOfModules.toSheaf R) := by
    have hiso : Lsh ⋙ SheafOfModules.toSheaf R ≅
        PresheafOfModules.toPresheaf R.obj ⋙
          presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat :=
      PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)
    have hcleanToP : Limits.PreservesColimitsOfShape K (PresheafOfModules.toPresheaf R.obj) :=
      (inferInstance : Limits.PreservesFiniteColimits
        (PresheafOfModules.toPresheaf R.obj)).preservesFiniteColimits K
    have hcleanPTS : Limits.PreservesColimitsOfShape K
        (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat) :=
      ((sheafificationAdjunction (Opens.grothendieckTopology X)
        AddCommGrpCat).leftAdjoint_preservesColimits).preservesColimitsOfShape
    have hcomp : Limits.PreservesColimitsOfShape K
        (PresheafOfModules.toPresheaf R.obj ⋙
          presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat) :=
      Limits.comp_preservesColimitsOfShape _ _
    exact Limits.preservesColimitsOfShape_of_natIso hiso.symm
  -- The counit of the sheafification adjunction is an isomorphism: `Gsh ⋙ Lsh ≅ 𝟭`.
  have counitIso : Gsh ⋙ Lsh ≅ 𝟭 (SheafOfModules R) :=
    asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit
  refine ⟨fun {D} => ?_⟩
  have key : Limits.PreservesColimit ((D ⋙ Gsh) ⋙ Lsh) (SheafOfModules.toSheaf R) :=
    preservesColim_comp_transfer (D ⋙ Gsh) Lsh (SheafOfModules.toSheaf R)
      (lshPres.preservesColimit) (compPres.preservesColimit) inferInstance
  have hdiso : (D ⋙ Gsh) ⋙ Lsh ≅ D :=
    (Functor.associator D Gsh Lsh) ≪≫ Functor.isoWhiskerLeft D counitIso ≪≫ D.rightUnitor
  exact Limits.preservesColimit_of_iso_diagram (SheafOfModules.toSheaf R) hdiso

-- Main Statement(s)
