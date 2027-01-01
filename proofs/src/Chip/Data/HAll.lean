/-
Chip.Data.HAll: the stored rows of the key heads of each attention part (generated).
-/
import Chip.Data.H1_0
import Chip.Data.H1_1
import Chip.Data.H1_2
import Chip.Data.H3_0
import Chip.Data.H5_0
import Chip.Data.H5_1
import Chip.Data.H5_2
import Chip.Data.H5_3
import Chip.Data.H5_4
import Chip.Data.H5_5
import Chip.Data.H5_6
import Chip.Data.H5_7
import Chip.Data.H7_0
import Chip.Data.H7_1
import Chip.Data.H7_2
import Chip.Data.H7_3
import Chip.Data.H7_4
import Chip.Data.H7_5
import Chip.Data.H7_6
import Chip.Data.H7_7
import Chip.Data.H9_0
import Chip.Data.H9_1
import Chip.Data.H9_2
import Chip.Data.H9_3
import Chip.Data.H11_0
import Chip.Data.H11_1
import Chip.Data.H11_2
import Chip.Data.H11_3
import Chip.Data.H13_0
import Chip.Data.H13_1
import Chip.Data.H13_2
import Chip.Data.H13_3
import Chip.Data.H13_4
import Chip.Data.H13_5
import Chip.Data.H13_6
import Chip.Data.H13_7
import Chip.Data.H15_0
import Chip.Data.H15_1
import Chip.Data.H15_2
import Chip.Data.H15_3
import Chip.Data.H15_4
import Chip.Data.H15_5
import Chip.Data.H15_6
import Chip.Data.H15_7
import Chip.Data.H17_0
import Chip.Data.H17_1
import Chip.Data.H17_2
import Chip.Data.H17_3
import Chip.Data.H17_4
import Chip.Data.H17_5
import Chip.Data.H17_6
import Chip.Data.H17_7
import Chip.Data.H19_0

namespace Chip.Data

/-- the 6 key heads of attention part 1 -/
def hlits1 : List (List (ℕ × ℕ)) := [H1h0, H1h1, H1h2, H1h3, H1h4, H1h5]

/-- the 1 key heads of attention part 3 -/
def hlits3 : List (List (ℕ × ℕ)) := [H3h0]

/-- the 16 key heads of attention part 5 -/
def hlits5 : List (List (ℕ × ℕ)) := [H5h0, H5h1, H5h2, H5h3, H5h4, H5h5, H5h6, H5h7, H5h8, H5h9, H5h10, H5h11, H5h12, H5h13, H5h14, H5h15]

/-- the 16 key heads of attention part 7 -/
def hlits7 : List (List (ℕ × ℕ)) := [H7h0, H7h1, H7h2, H7h3, H7h4, H7h5, H7h6, H7h7, H7h8, H7h9, H7h10, H7h11, H7h12, H7h13, H7h14, H7h15]

/-- the 7 key heads of attention part 9 -/
def hlits9 : List (List (ℕ × ℕ)) := [H9h0, H9h1, H9h2, H9h3, H9h4, H9h5, H9h6]

/-- the 8 key heads of attention part 11 -/
def hlits11 : List (List (ℕ × ℕ)) := [H11h0, H11h1, H11h2, H11h3, H11h4, H11h5, H11h6, H11h7]

/-- the 16 key heads of attention part 13 -/
def hlits13 : List (List (ℕ × ℕ)) := [H13h0, H13h1, H13h2, H13h3, H13h4, H13h5, H13h6, H13h7, H13h8, H13h9, H13h10, H13h11, H13h12, H13h13, H13h14, H13h15]

/-- the 16 key heads of attention part 15 -/
def hlits15 : List (List (ℕ × ℕ)) := [H15h0, H15h1, H15h2, H15h3, H15h4, H15h5, H15h6, H15h7, H15h8, H15h9, H15h10, H15h11, H15h12, H15h13, H15h14, H15h15]

/-- the 16 key heads of attention part 17 -/
def hlits17 : List (List (ℕ × ℕ)) := [H17h0, H17h1, H17h2, H17h3, H17h4, H17h5, H17h6, H17h7, H17h8, H17h9, H17h10, H17h11, H17h12, H17h13, H17h14, H17h15]

/-- the 1 key heads of attention part 19 -/
def hlits19 : List (List (ℕ × ℕ)) := [H19h0]

end Chip.Data
