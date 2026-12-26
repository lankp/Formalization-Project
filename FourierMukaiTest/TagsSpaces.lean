/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukaiSpaces
import FourierMukai.Tags.Attribute

/-!
# The tags of the library `FourierMukaiSpaces`

Prints the tags (`@[paper KEY "label"]`, `FourierMukai/Tags/Attribute.lean`) of the declarations
of the library `FourierMukaiSpaces` and of what it imports.  `scripts/tags.py` runs this file and
compares its output with the labels of the sources registered in `sources.toml`.  The file is not
imported by the root of the library.
-/

#paper_tags
