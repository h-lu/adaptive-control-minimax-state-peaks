module

public import PeakReview.Proofs.MixM4.Part0036

/-! Mixed root 4, leaves 726377 through 745939 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrrrrlrllrrllrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d38d39c7630dc6c6cd86cd8d9b02e5a735b11b4c6d35a366d06b536366c356a6b51b4d813a6d9c686ce61cecc39b6605b5a4e34d969b691e4c366c6cd86cd8d9b0235cda386cd878ce66cd86b5b036c17333671a366c6cd86cd8d9b026cd8b59ad0d9b16cd88d6e8c7472d6c6cd86d35a0dcc10e671b31b36366c36705b36366c366c6d835a6d46b35a4d9c86d368d9ad026e8dd60d9b82da7646d31b4e8e741b536366c366c6d360474d6ccd9c0f0dd1e0b6719b631b3636371b1b04d9d31b361ba366c17333671a366c6cd86cd8d9b020d9ad1b3615b29b66370ad946b4d68d69ad82b714d99b361b36366c15b6286d8e2b6536715ce28d9ad86ce7056cd8a6d8d9b0db60ad9b140
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrllrrl part_llrlrrrllrrrrlrllrrllrrr

theorem part_llrlrrrllrrrrlrllrrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrrllrl part_llrlrrrllrrrrlrllrrllrr

theorem part_llrlrrrllrrrrlrllrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrrrllrrrrlrllrrlll part_llrlrrrllrrrrlrllrrllr

theorem part_llrlrrrllrrrrlrllrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4e2db26d1369c5b64da23365b272d91c9b2d69365b226ba4d68cd96ad26cb644635729ab991c6e4e2d6c9b44da716b64dc88d837166e2c5b362d366c5a2732ce7168b66c5a6cd8b44369c5b4e26ce2da7119b2d9356c8b65ad26cb644d69b45b2d9365b2231ab9935728cdb2716b64db226ce2d6c9b511b06cb394b9b169cd8b139969ccb45b362d366c5a20
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrlrrrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4ec8ecd89d835a7474e8366c6d4da1b366c0d3696d4d66cd826cd8b711b4d8b7135ab1b3621cb66b1b3636c135b369c2396d359b3609b362dc41ab3563b1d856a6e8ad4366d1cab5355a818ea74753a87366c36c16cd8b4dad88da6b626e0d6d89ad1b2e4dad883669cb361b38d59b0236cd89d87a31b4ec8ead68781b4d8d9b0da6c6cd816cd8b936a9b3623a6cd89ea0e5cd6b09b362d1ad2d39ad8836566ad1ad361b8ad36568da5a6b409e4d6ce0d9cc3aa6b61e4d6ce3602e6b6278731ad8b4e6b6236b62706cd366c366c6cd810
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrlrrrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd9b13d0db518d69d9b11b69b13b0369b1b361b4d8dc9b02d9b169cb474d6c4e872e744d9b168d9b169d35b106b4d5a356a6acd5813c9b273961d96363c9acd816b4e3935b169b691cdb13836b46b4d68236d466cd8e369c1ae718735b13c366c6cd86cd8d9b03d19b3639b0da6d01734e8e635b169cd6c4735b13835a6cd86b36366c09b362d9b1367316cd88e59ac6e9335a396b410
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrlrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrllrrrrlrllrrlrrrlll part_llrlrrrllrrrrlrllrrlrrrllr

theorem part_llrlrrrllrrrrlrllrrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d33a639974c366c6e361b36367304d9b1b38b5a7436716ce20e66c73361b8d8b5a6b4371b16cd886cda7474c6d3a3a740399cc6e616cd8d9b0d9b1ad826cd63a6ce1b67047336365b0dc6c6cd86b6366c1366ce2e9d0d9c5d3a00
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrllrrlrrrll part_llrlrrrllrrrrlrllrrlrrrlr

theorem part_llrlrrrllrrrrlrllrrlrrrrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36698d9b66c0d9b1b0d69aad651b634db1a1ad35a35a6b40d9b1b361b36366c1ad35695a8d69ad0d69ad1ad35a03666b66c472d66c741b35b348d5b59b01aad3666c56b8a3666d1ad62e435a6ab546b356ca06b9ad1366c5e235a6d4d9b10dc9ae6b446cd6839a73456a6cd366c2b51ad2b535a95b286b2b5366c715a8d569b3362b6500f4e18
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrlrrrrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd98d9b66c0d9b1b60eb1b65a19b3686d3836b36361d986db0ecc1b4b5a7633984dc6c5d35b308d56e26ccd6c366c435b526b66cd846d356d880d6a72b991b1b3596cd2361cd8cd9b1b06ad3665a2d9b34b644d9ad16cd8c1ab536716ce233665a9b362d9b11b0d9ad19ad3996ce230d9c5c9b38b645b362e6c4d9b16cd88c6ad4d5ca33665b389b38b66c4603973870
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrlrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrllrrrrlrllrrlrrrrlll part_llrlrrrllrrrrlrllrrlrrrrllr

theorem part_llrlrrrllrrrrlrllrrlrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab935ac6cd88da6b361b5a8369ab91b363369a0d59ad16b4d689ab58cd5ab446d335a4d9c86ab54d659b33628d6c66cd89b4cd6902d6e26cd8b91b4da9b3621b4d6d88d9b41b2b39c568d69ad169ad5a2d0d95a6d8da2b51ad35a56a04d6a66cd8b6a1b6a46b4d68d8e5b362396b35a3a06b396366c365a6b4b91b3605b362d36a68da9ad89e8396da26cd8b46b4b4da6b620d59ab1cb361b2b365635a969cb408
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrlrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b2da73361366c5cda235a6b1b26b58dc6c435b589b34b66cc46d359b1c8366c7615b36c29b362b6c6d851ce3b0d9c2cd69b26cd14e71b166b4d6366b60a1aae6539576328d995b34a6cd8ad9ce1b3140d9b33985ab6635a6c6ccd827368b6a6b359b0472e6d1366c5b886e5c8d9d38e7035b2d91cb98d9b1b361b363602da72e6b441b2b36563a6d15a6da39ad0ad436569ce2b46cd2b5369ad1b3456a035a6b46c6e2d9b11ad63369b16d581b362d935cc5c8d66c66e2da6c41ccad5365728d6c59cb1b9a2b94356a6ab546cad4d9b1b615acda281b8ba6b61366c5c8d9b1726d58d9b10da9b3366c16ae668d69ac6b4d9b026e2e9ad9a11b8ba6b584da6c5c83566ac6cace561ab3958e715a736c2b40398
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrlrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrrlrrrrlrl part_llrlrrrllrrrrlrllrrlrrrrlrr

theorem part_llrlrrrllrrrrlrllrrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrllrrlrrrrll part_llrlrrrllrrrrlrllrrlrrrrlr

theorem part_llrlrrrllrrrrlrllrrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9cc366c6b60b5a75a46d93b06d3a369d81b5368db26d4366c6d36072366c6b61b35b05d938ec63a71d30d9b1b361ce366c08dc6c5b8d89ad8b66c46b6693ab35a0d9b1b361b36366c0db3687a1b36366c366c6cd80d9d46ce366c3671b3606d9b0eb0d9b1b361b36366c026b5a36b436c5b5a0ead871b366c36cd81cdad98370764e35b386d9c0ec66b66c36cd804359ac6cd8d85b3a39c3671ce0dc6cd86cdc09ce370ba66c74cd86cd9b0d9b046ce3662e7474738e1b36366c39c6c136c5b626d8bb11d3372790e99b670ecc0e66c733c9d020
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrlrrrrl part_llrlrrrllrrrrlrllrrlrrrrr

theorem part_llrlrrrllrrrrlrllrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrlrrrl part_llrlrrrllrrrrlrllrrlrrrr

theorem part_llrlrrrllrrrrlrllrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrlrrl part_llrlrrrllrrrrlrllrrlrrr

theorem part_llrlrrrllrrrrlrllrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrrlrl part_llrlrrrllrrrrlrllrrlrr

theorem part_llrlrrrllrrrrlrllrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrllrrll part_llrlrrrllrrrrlrllrrlr

theorem part_llrlrrrllrrrrlrllrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b363670db360b66b384e966b62e91b6636239969b38b51b6636274d59b32d40e99ad98e85aba668d69ac6b4d6826cd8d6c36cd82d9b3846cd8b664d9b16cd88e676313966d2e1b98db3820d69acd1ab358d66b02d9ab16e58c9b68d8b51b66362e64d66d2d1b3621aba668d9b1b35a0b699a6b4e8e986c4d9ac5b9632366d316b963626b63a36b60b641b358d69ad04
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d334e5a791d30d69b346cd366c0b5a71cc6b4d68d69d074d6b413671d364da16ada668e235b1c6b65a36c16ada668ec6cd6826b5b1396cd88ea6c436969b691e931ad36968d69e41b36366c359b1b3605ad3a5a3969d0d726b46b4e5a0d69ad1ad359b026e53395ae4743669b361b36366c0b969d1d31ad3968d69d06b5a35a6b411cccda71a366c6cd86cd8d9b02d69d1a6b4da3a61ad35a35a6b413667396385ab699a366c6cd6820d69acd86b358d66b02
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ada6d1c3a3c99b36366c35b1ad81ae6d1c0ba669d2d3c8e986cd8d9b0d9b1b3604d9b1b361b8d9b05ad63a396cb91b608d9b16cd89d2d9b11b638d6d3361b609ad638d9b16d436ce1cc436d2669ad3d23a61b36366c366c6cd816d2d36d23d2635a6d2d1cb4f20d9b1b361ad4d8d9b027396d238dca7334d9b1ad81b9720bc99a72d3a3a61b36366c366c6cd811adc6366c35ad8d9b0e6d06d82e666d38d1b36366c366c6cd81366c5ad89b362d9b11b638d6d3387420e5672b1b368b4db161b8ad36568d9b15a9cd8ad02
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrrrlrl part_llrlrrrllrrrrlrllrrrlrr

theorem part_llrlrrrllrrrrlrllrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrllrrrll part_llrlrrrllrrrrlrllrrrlr

theorem part_llrlrrrllrrrrlrllrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad8e8d9b1ae60b966b4e3a61b5a35a6b41366c6b61b3635b05b3562366c5b389b362d9b11ccd6b1b609b5335b16d4366c6ce1b66c10d9a6cd1b39c366c16b4f2372635a746d3c83669b361b366c09cd6c39c2e999d33a61b35a366c11ae6366c36731ae60ba666b4e8e46b4d9b0d9b1b3604d6c5ad89ad8b5b11b4cd6b1d083566ac6acd586ad3568d95a72b0359ad3391b85b4cd35a6d1b4c326cd62d74cc51b3562d5d33464dad86d9b05ca1cb4e8dc98d69cb474b4dc835a6b46b4d682d69ad1ad386b4d68d69ad06e13a66ad63a1cd6c85b4cd35a6d1b4c323a669cb4e8e986b4d68d69ad05ad33935a6b46b4e0dc26ce69b0b56d334641ad35a35a6b40
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d59ac3566b1ab3560
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x72db44d9b168d9b45a74d6c439ad616d6359a6ce36609cb9b446cd8b6d13966b91a0e6da15a6e2b46b359b0ad4da56a1b636c2b5366c56a35a6b1b366c15ca6b366d0ae503745d3626b91ae4d6c5a1b5359b1b363660d5ad1b68dad036d61b4e6c0b745d35b3426bc41ad359ac35ac6acd580d6c59ada46b6961b362d6c4d968d5ad19ada41ab36359b0e5729ad1cad4d5a81ad36968da5a6d0d97389ad1ae4da5a0d66b46b4d680d35b169d35b11cd6c4f06b7135b168d5ac69cd6c41cb4d68da6c35ac56a72b51d2d936816b4d6c5a36c5a6da43973689ae46b4d6c5a0d69ab3586b358d59ab026b6963a35b166b691b6960d9b1b361b36366c0b6969b46e4c6b4da5a36969ba41ad35a35a6b410
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad8b4e68e6d270d726b62d1ad8b4e6d8835a6cd86acd58e59b02d69ad1b4b4da1cb64d68d69b4b41d6366b4136a66d2cd72374a1ab64d96c85ad3a3a635a72d1cb4e836237499a6d2d3748db4986b4d9b0d9b1b3605d2d368da635a74b474b4da0dad1ad35a09b4e3729b26e50ba666b4e8e986e10
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrrrrrrlrl part_llrlrrrllrrrrlrllrrrrrrlrr

theorem part_llrlrrrllrrrrlrllrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrllrrrrrrll part_llrlrrrllrrrrlrllrrrrrrlr

theorem part_llrlrrrllrrrrlrllrrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x736c2b4db15a366b1acd6856a6b4d6a2b50ec715a9ccad46cd68d9b0ae536c9b15ca0
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3a3b1c3a74764e0d9b1b361ce366c0b5cdb09ad8b91b4d8b9366cd886b66d36135b48d9b1735c26cb90732b94d5728d5a9ad45b535b226cb6b10d5a9ab51ccad9b1d85356cd3b0a04e9c74e1b635b0dad816cb4dad88e6b627835c9b46ad36b620da9b1b4d86d3636c9b408ecd89c731d9a4e8ec706cd8d9b0d9b1b8d816cd8b4e9ad88e6b627835e26b62d1ad2d36b620e96d26d1b361b2b5b14d5d28e5b49b409d37330d9cc3a7661d36cc0b6d89c69b2d36d236d261b36366c366c6cd810
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d6c4f0f4635a7646d66b438366c6cd86cd8da6c0b5b169cdb11cd6c4e1adc4d6c5a35b169cd6c41ab36366c36569ab472e4d6813c9ad9c1b5c87535ad0e9ad9c6c05ba4cd36969ba46da4c35a6cd86cd8d9b023d19b36366c3a6d06f0d86d6c4e366c6cd86ce366c0f19ad8d9b0e6d01736938e4d6c5a6da46da4e0d9b1b361b36366c09b362d9b13678c5b36235cb4761b93366c66d8c35d33810
  decide +kernel

theorem part_llrlrrrllrrrrlrllrrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrrrrrrrl part_llrlrrrllrrrrlrllrrrrrrrrr

theorem part_llrlrrrllrrrrlrllrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrrrrrrl part_llrlrrrllrrrrlrllrrrrrrrr

theorem part_llrlrrrllrrrrlrllrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrrrrrl part_llrlrrrllrrrrlrllrrrrrrr

theorem part_llrlrrrllrrrrlrllrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrrrrl part_llrlrrrllrrrrlrllrrrrrr

theorem part_llrlrrrllrrrrlrllrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrrrl part_llrlrrrllrrrrlrllrrrrr

theorem part_llrlrrrllrrrrlrllrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrrl part_llrlrrrllrrrrlrllrrrr

theorem part_llrlrrrllrrrrlrllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrllrrl part_llrlrrrllrrrrlrllrrr

theorem part_llrlrrrllrrrrlrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrllrrrrlrllrl part_llrlrrrllrrrrlrllrr

theorem part_llrlrrrllrrrrlrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrllrrrrlrlll part_llrlrrrllrrrrlrllr

theorem part_llrlrrrllrrrrlrlrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b8
  decide +kernel

theorem part_llrlrrrllrrrrlrlrllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cb39639b5a16736b42c39b5a169cdad0b1ad356a356a6ad42d35a6ad46ad4d5a85a0
  decide +kernel

theorem part_llrlrrrllrrrrlrlrllrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x732d4dc9c5b8c8b669ad34d9864d669ad8d9a16d68a366c5ad361b362d9b11ab59a326b359a9ad0d66b584369c78c6b4e8db2706d8d6c19cb4da39a635ca6b46e2d39a0e272d9b0e5d22d669ad33698646ea32da6c36b62786c6da8cd682e699cc6d8b4e68e6c9c1c4d9b16b35a1b358b66c46ad36997288366cd1b5686e1ac5b3668adac5395ca1b3358d69ac6b4d0d6c6ab66435ac6d6839722d66b1ad358d69a19b34d996cc26cd62dad110d66cd86d89ce1b536c386cb98d9732359b2d44d9b1b688d669b4cda61ab5356b21d36b01ab535a3969b0db15b29ab51b2b94e5a80
  decide +kernel

theorem part_llrlrrrllrrrrlrlrllrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0cd9b1ccd984d9b19acd9b08d9a6ce61c6b363669b3426b6335b344366c6cd8733698d56d3074d9b1b36073339986ce6399cc3b1c359c6d361acd8da6c1c366c6c6cd8d9cc3035b31ad9835a6b361b3627361b5a36b43c1b32d698d56ce23d19366e1b3623666b1ad3639a686b2d6355b321b58d6b406b4d5a8d69ab506366c5b629b2d46b366c2e536c721b8ada6b45365b28d6c6b516b366c29b362d9b107332d69b0dad1b626c66d8da38c30
  decide +kernel

theorem part_llrlrrrllrrrrlrlrllrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrllrrll part_llrlrrrllrrrrlrlrllrrlr

theorem part_llrlrrrllrrrrlrlrllrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d8ae536c5a8d9b1729b390d9a6cd856cd9b0a6d8ad946ad9a32dad14d9ad17283665ad361b6364d8b671c44e69a6cc6d8b539a36c726c1accd6359b16b4d035ab46d89cc6d36361acd8d5b342dac5366b1b623669acd3661b3589b4da06ad35a35a68d95ca6ad472b539681ab39c6723669ad34d980
  decide +kernel

theorem part_llrlrrrllrrrrlrlrllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrllrrl part_llrlrrrllrrrrlrlrllrrr

theorem part_llrlrrrllrrrrlrlrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrllrl part_llrlrrrllrrrrlrlrllrr

theorem part_llrlrrrllrrrrlrlrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrllrrrrlrlrlll part_llrlrrrllrrrrlrlrllr

theorem part_llrlrrrllrrrrlrlrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b3a9d469a3674b4d0
  decide +kernel

theorem part_llrlrrrllrrrrlrlrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad66b1936716a36c6c5ad8e986d2d9b10d5acd629b2d46cd8b699365a8366cd86cd8366c6cd87316b4e8d69d0d9c5ad3a0e46cd8cb6731b398646cd399b0db1d8335a7474c6b4da35a741b8359ad16b3a672306cd8d9b0cb6716b4e86ce2d9c4732366c65b398d9cc348d9b1ccd876319ad368d69d90d69b46b4e835b1b611ad8d2e99d31d38e986e881ad35a366cd80d96a6b646cd69ad0dad3681ab535a3569b9906cd8db06cad9a6cd84d9b16d28d9b16b99a26cd8b66c43656cd8d96c346ad9b451b32e669b39868d9b16b58a0dac6cd80
  decide +kernel

theorem part_llrlrrrllrrrrlrlrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8b65365a8d9b16cc9b369b10d5b629ab51b38b6535b3620d69ad16cd8d96c31b2da6b4469ad3668cb6731b39864da65b36366c321b4d68d96c6ad90e6d35a0d68d3669b3619b398d9cc31b4b66c6cd861b0369c76386b64e8db2706ad94d6a369b16cd8a6cb66c435b26d16ad9b14d96ca0365b26b646d35b21b2d935b2369b640
  decide +kernel

theorem part_llrlrrrllrrrrlrlrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrlrrll part_llrlrrrllrrrrlrlrlrrlr

theorem part_llrlrrrllrrrrlrlrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd6356b46359ad1b360e71cc6ce39c1b3561b363666cc6d9c0356b4d9a346cd8b661b9c36359ad1b63b0366b1b360366b46cd9b035d33466b359b09cb691ccdac4da6d5a1a1ccd3a6730dc35a69b31b362d69b418d6c65b3399b08d5d3346e1ccd35a746d30c6cd636b106e0da6b46cd86d9ad41ad63669b660db50738b4d9ad368359ac6cd86d9a6b601b6366c1ae4db18d9b19cc3696d689b362e46cd8e9359ad1830
  decide +kernel

theorem part_llrlrrrllrrrrlrlrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6adb14d96a36c6c5b632738b66c4356cd8a6b946ad6b1939c5a8366c6cd835a6b615b36365b09b2b6b451ab668cb5a6cd61366c5b6286b4d6c2b65b1b2d918dc56d35b0a3669b3619733698d96d30d1b632d9a6cd8506db035a9ad1b2d9b136c86b535a365a9ad906d8db072b94d96a366c5c9b2d0d95ce29ab51b2b6b4539c5ca0e0
  decide +kernel

theorem part_llrlrrrllrrrrlrlrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrlrrrl part_llrlrrrllrrrrlrlrlrrrr

theorem part_llrlrrrllrrrrlrlrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrlrlrlrrl part_llrlrrrllrrrrlrlrlrrr

theorem part_llrlrrrllrrrrlrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrllrrrrlrlrlrl part_llrlrrrllrrrrlrlrlrr

theorem part_llrlrrrllrrrrlrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrllrrrrlrlrll part_llrlrrrllrrrrlrlrlr

theorem part_llrlrrrllrrrrlrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x763b0
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab5356a356a6acd582d356a6ad46ad4d5a85a3566ac72b39586ad3568dc569ba2b416e26acd53566ac3569ab46e2b36560b710d696ad35686b4b59ac45b89ad2d5a6ad0d696b3588b711b2b4d95a371b5a15a9b64e5b22b50e715a7362b4735a366b42b5365b26b6615a82dad1cd6a136569cad1d6366b42b53a6b6456a1cdb0ad4e6c568d5a6b46d356a166a6cb64d6b4c2b505b58d66ad420
  decide +kernel

theorem part_llrlrrrllrrrrlrlrrlrrllll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x72d34da68d5a9cb46d8d39a0d8d666b1b362d69a18d66b535866b4d66c22e69a6cc6d2d39a3671b0716b3635a69acd0c9ad35a5b22d9b3450d66b46a6d361b636c3706b5366b46a366c6d869ad8db01acd8b5a6b4371c65ad4d681ad336c66d8c6e60d666b1ad35a35a681ad935ad238d6ca6ad6947066b62e536c7236b1b61b835ca6cd8b946b4d8d36c6b580db4735a0b5a6b46b4d86b535a35a6b41c4e66b1b46cd68d8d5c8da66d8c1b85accd635a6b1ad34320
  decide +kernel
