module

public import PeakReview.Proofs.MixM1.Part0013

/-! Mixed root 1, leaves 274296 through 293805 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlllllrrrrlrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x739b0e6d0e5b0db1d46d3a1ad0db89b5a46c737388dc986ad91b65728cd9b3651d0c365b3636c1ad986b361b2d6635a8e86cd8d8d96c9ce29b34366c71b356a366c0d95cb0d695b34b510d969749ad4a738b4d6c535a3537389b46cd1b2b350e8e93a55a5ae2ba5358c50d731b38d6c1b369b590e6d90d99e360db1d586d8ea1ae41b64d8d9b0da9b1ad8365b3636c1ad986b361b2d6635a8d681b38e35a4d96cc5ae48d9b1ab64b646d5686b46b49ce2e4d714d68d4d9ccb91b346b2b350e8e903674a99ad35b15d28d0
  decide +kernel

theorem part_llrlrlllllrrrrlrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b9c3c371b0e673635b06b9a1cb4d68371ce1b8e706e370d9b81ce3636c9b9c46cd839c6c6cdcc8d9b0371b1b8d86c0d9b1b9c4db38873636a6e7106c6e64db388d9b0d7499ce2d939c5c839b991b361b5935d2356a732d90359b06d4dce236cd89b66c4366d46d9c4db3620e5a36b49ba46ad4e65b21b366c56b4a1b67136b48d9ab0d9b38b59366c50748396c6e4d8d9b0739c3c39b1b8399cd8d9b072e6c1ce36341ce6d439c36366c6d5ac8d9b06ea6c1b360d9b1b9c4db38873636a6e7106b1b9936cd88d9b0d749c738b7136716c8366e711b361b5935ad2356a738b710396c40e5a69a738b7138d946d346b2d8d9726c6ac369b40
  decide +kernel

theorem part_llrlrlllllrrrrlrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrlllllrrrrlrrlrl part_llrlrlllllrrrrlrrlrr

theorem part_llrlrlllllrrrrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrlllllrrrrlrrll part_llrlrlllllrrrrlrrlr

theorem part_llrlrlllllrrrrlrrrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cce71b0b97531356cc5d2366c6a9b3635a471b526ab5a628d66b52a39c6c738dc1ad46d68e366cd1d09ccd39b46c33975311b4da4d9b2355acb0d99b44d9a6a9b4d691c7521ae4ba4e94d56cb15d4a0
  decide +kernel

theorem part_llrlrlllllrrrrlrrrllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x79c70db46c6e6366c36c6d80d6d68ecd81adb4766c03c71b8d8dc6e06b4d9b360da6b9836c6d874e1ccdb0db1d01d8f0da6cb646cd720ec71b356a366b403b1cd8738738d8dc6e06d4d8d9b360e67360dad1c6cd68ea07370dccc6d0e71b36c0e669ce360d9b361adc57286d4dc8d9b0d9ab5365074bac606cdb136a365b3626cb6c4366d89b46cb396a0db1b3631b366c61b34b593696cd21b635a4d9b48d6a80
  decide +kernel

theorem part_llrlrlllllrrrrlrrrllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e38dc6c6e37035a6cd9b06d35b06e36c3a70d9b61b3a03b1c6cd6c8d9ad078e366b51cd680e6c6d86cd371b06cd98d6c6b60d731ad8d6c0e9c69b63a3981d9b0ec366c6cb646cd8d96c83b61d86b4d369ab00e71b536c8738d9b506cd39c6c1b366c36cae50e746cd86cd9b283975306e368e98e6d86d9368356cc35aae51d1b3668f2a1d06cd8d9b18db1b3630d9b16b49ad8b6690d9b1ad26d36691ad50d9b1b36346cd8d9b1c1acb36696a1ad33669aa20
  decide +kernel

theorem part_llrlrlllllrrrrlrrrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlllllrrrrlrrrllrl part_llrlrlllllrrrrlrrrllrr

theorem part_llrlrlllllrrrrlrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlllllrrrrlrrrlll part_llrlrlllllrrrrlrrrllr

theorem part_llrlrlllllrrrrlrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ed8ec0f1c766b4735a039763c1ce39c70dc738c39c738738e70478f0f3877039d1ce361ce39c6c1ce398e71ce0d80fb1d81eda36c07c70d9b8c6e4738e70dc6e08e71dc3b0738e71c371ce30e71ce1ce39c103ce3371873939c4e69ce2365ccd11e3c39c6738c39c6c738d85d486e39c371ce0d6c366733616366c6cd8746ad9287719b30e69b89ccdc473a3639c7308e71ce339c61ce39c39c7382d9733443673873706cd8738e371c2e91b36366c35b0d99ccd8580
  decide +kernel

theorem part_llrlrlllllrrrrlrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrlllllrrrrlrrrll part_llrlrlllllrrrrlrrrlr

theorem part_llrlrlllllrrrrlrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x72dc9b0f363c1e60e71ce39c39d8398739b4370d9b1b361cd8d9b03b66c3b600f16e386db0d8d9c6c1d8e6c39c39c731ce39c0da9b1b366c1cce6c1ad68e366d1d01ce36c69ac39c6cd360e6b47686cd8d935b1b21b5a3b435a66d3403c99cb714f363c1ec6074e5b383c5cdc3706e6c36369b61ad80f3879c1ce36726c39c734e00e71b1cb91b4e398d68738e639c73835b236b4673668e8476c3b0d99b30f1c7436cd875b06ad91ba21acb5a4d5b25d2359b19d26ad6286b58d9b1b360e71b87386ccdc706d8db0da70d720e5b3361ad70763c3666cc39c740d5b36273398b5a46cd8d68d6c4d66c66b480
  decide +kernel

theorem part_llrlrlllllrrrrlrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1f23ec780dce36726d079c366e31b46e39c371b820f91bb383738e6c7103e3c1b8e4e639c71ce38479b1cd839c6e2738d91ce3639c6c21ce371ce1b8dc0e5c96c8e6e1b61b36366c1b8e3718b9079c3671d8e3988ed8ec1ce3939a39c6e1ce370435cd8e706cb1b8f0d9b1b360d99c96c80
  decide +kernel

theorem part_llrlrlllllrrrrlrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrlllllrrrrlrrrrl part_llrlrlllllrrrrlrrrrr

theorem part_llrlrlllllrrrrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrlllllrrrrlrrrl part_llrlrlllllrrrrlrrrr

theorem part_llrlrlllllrrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrlllllrrrrlrrl part_llrlrlllllrrrrlrrr

theorem part_llrlrlllllrrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlllllrrrrlrl part_llrlrlllllrrrrlrr

theorem part_llrlrlllllrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrlllllrrrrll part_llrlrlllllrrrrlr

theorem part_llrlrlllllrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6e4db63c0d9caf1c46dcc86b46cd745ad23678e2d744365b20dbc781b38d8d9ccbc711b7321b2e40d69ec38e70e7ad073835ac86b4e71cc78e39c18764eae486ce7ac1ce1cf60e706cd339b47035a7ab90f0e70f9721eae660738356b20e797240
  decide +kernel

theorem part_llrlrlllllrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrlllllrrrrl part_llrlrlllllrrrrr

theorem part_llrlrlllllrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlrlllllrrrl part_llrlrlllllrrrr

theorem part_llrlrlllllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrlllllrrl part_llrlrlllllrrr

theorem part_llrlrlllllr : start.l.l.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r (by decide +kernel) part_llrlrlllllrl part_llrlrlllllrr

theorem part_llrlrlllll : start.l.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l (by decide +kernel) part_llrlrllllll part_llrlrlllllr

theorem part_llrlrllllr : start.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad365b31366c6b48e6b4c35a6ccd926cd8d5ac47360
  decide +kernel

theorem part_llrlrllll : start.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlrlllll part_llrlrllllr

theorem part_llrlrlllrll : start.l.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd3364b5a935a5b34d1748d93655b372336626aad56cb2468
  decide +kernel

theorem part_llrlrlllrlrl : start.l.l.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1f9721c63ec85e3c2d9acb46d1b360d9c6b35b03999c6b48e9d91b035753a8ad50
  decide +kernel

theorem part_llrlrlllrlrrl : start.l.l.r.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cae9c5ac6d1369748e56b48d4dcb661ccad691ea1b2e4754e370d68736ce23c2e6c6d946da1ad0dce26d9b11ab5b1396b486e7136ce26cb5b105b3996c9b3628f4a8e732d91ad6574a0d68369b1a6d3616b49b2d99a2e90db2d98736ce23c2e6c6d651b686b607338b5b1369b1b1b64d85ae48365ccc356b4ad69466ad666b6268e186aad952d5cb2931b666cd8399c5b38e5b0d0f46e5839c67235cb31d51ba86ad0d9d156aa961acb50
  decide +kernel

theorem part_llrlrlllrlrrrlll : start.l.l.r.l.r.l.l.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x75a35b360d966c36c9b32d0ecd1b1b6835aca366c6b61b363a1ab35946b4b5a4d6872d9b0d9b1ad8366cb0d65ad26b41d0db46d4d1b51b363685b4b5a5a4cd9a9ccb5b1351ad08da676316ab6649d28f1b85b64d8cda61ccd99b360d9b0dac9b343b31b1b60e955acba4d4c1b3635a36c9cb4c6b691b398da1d072cb9b466d3135a5ad20
  decide +kernel

theorem part_llrlrlllrlrrrllr : start.l.l.r.l.r.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x776703376706e5b3607d0739c6cd8e5c90ecd9c1b36366c366c60dd4763671b36300e5bc74c361e4e3d9c1e70f20e35ac7670d9b1ad81e63ce0dd81b2d996b6239c6b61b3635a1cad71074ece0f2636ccd1cce66b60d6803ecc16d99b35a0ed90f47072d35b386ce366c0e6da873866ce366c39b1b593561ba9b06cd80f6706d9c6ce366c036c9b3635a366c61b35a5ad21b65ad1b3630e6cb5a406e74c36366ac6d1b435cc6ce359ad81b38d9c6cd83671acd681b38d3596b48d9c6b61b36355a36ad0d686b2d6907b23b2743a6b31b38da6c35981b335a5ad24d36b46ad6935a1ad403e3709cb78e986c1f90b72c6d91e38378e9c1c6ce369ab46d1ba00
  decide +kernel

theorem part_llrlrlllrlrrrll : start.l.l.r.l.r.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlllrlrrrlll part_llrlrlllrlrrrllr

theorem part_llrlrlllrlrrrlr : start.l.l.r.l.r.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1f88e9e2e66c60ba751b19b2cd56cc1ad63666b1cd8741cb2d691d993ac360
  decide +kernel

theorem part_llrlrlllrlrrrl : start.l.l.r.l.r.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlllrlrrrll part_llrlrlllrlrrrlr

theorem part_llrlrlllrlrrrr : start.l.l.r.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ebb1721c7a3836ccc71e71b1d8bb11d8ec3b1d8357483b0f97239c738762ec41d80
  decide +kernel

theorem part_llrlrlllrlrrr : start.l.l.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_llrlrlllrlrrrl part_llrlrlllrlrrrr

theorem part_llrlrlllrlrr : start.l.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llrlrlllrlrrl part_llrlrlllrlrrr

theorem part_llrlrlllrlr : start.l.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llrlrlllrlrl part_llrlrlllrlrr

theorem part_llrlrlllrl : start.l.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrlllrll part_llrlrlllrlr

theorem part_llrlrlllrr : start.l.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x79693732e648ec39aae9762470
  decide +kernel

theorem part_llrlrlllr : start.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlrlllrl part_llrlrlllrr

theorem part_llrlrlll : start.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l (by decide +kernel) part_llrlrllll part_llrlrlllr

theorem part_llrlrllrlllll : start.l.l.r.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x733639c730b5c99b1ad4b5b1363661359b345acd9a2356a5ab6626d0e71cc738e705acd2d9b139748d726355b349ab4b5b11b4d826cd399a2d9a6d33611b2d92d9a733613a5ad482d666c72ba5358d6616ad9a626b3668b5a4752b51acad5a5a35a35a6c356ad1b2b5946b4d60b597499d2a6b1acd653554d66a13666c6b38d85ab35a23669b33616b5626b52e904d749b1ac6b52d5ac4d8d9a174b4cd35ac5a74a6b08
  decide +kernel

theorem part_llrlrllrllllrl : start.l.l.r.l.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x74e8b666c6ce36613716b35a2359ac5acd9a26e90e9d85b363670d9b1b3609ce8b669b3611b34e66c2e66c6ccd84da5ad620b666a6cd3516b4a6cd8b46b3568b4e946cd364d99b22d694d9ac5a3569ab5169b36284
  decide +kernel

theorem part_llrlrllrllllrrll : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrllrllllrrlrll : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8e4d9b1a2d9b46ce86da361732371b3636174cd8da71d30b744399b1cc57336398b69b11ad62b56cd1720d9a7316cd8cb51b36358d9b1a2d9b1b31b4da174c86cab995b23669cc57334e62d5b102d9b46cc6d3616cd89ad35a29b34d98d6b0ad1ccd398b66c4d5ac5359b1586ccb54d69b14e55a3559acd29accac1366c5ab5a29ad1ad4d86cd8b5a6b453568d695ad629ac16ad4d5a88
  decide +kernel

theorem part_llrlrllrllllrrlrlr : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d2b66cd86db04e56b66c36cd82366c6cd86d8db066cd8d9b436c6d829b38d9b0e71b360b66c6d3a1b36369b050de326bb3878473632d9b194e71b361cdb05b36366c366c6d8282d9b1b361b36366c15b34d63669ac29b3358d99b0ad9b146cda366d0db1b60b9c6c4d9b1b3616cd88e9546cd8d8ad9994d9b1b3615b3628e665b326cd8d9a2d691a84d5ad8db09ad1cce6399b30b669b3453a56ca1bb1d84da366ce1b366c16cd35a29ad2b416b2d53596a88
  decide +kernel

theorem part_llrlrllrllllrrlrl : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrllrllllrrlrll part_llrlrllrllllrrlrlr

theorem part_llrlrllrllllrrlrrl : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b33366c62e669d33616c8d9b16b528d6a56b529ac366c69b363516d3a3a6369b474e0ba711b362d9a73345c86b3668ad9a6cd17523a574a0b669d3345ae6274a6b58b31d2b3474cd8da7474c2e6731359ad14d669b3358568d66cd16b626a6b58ac1359c6c6ba53635985ab4d5a88
  decide +kernel

theorem part_llrlrllrllllrrlrrr : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x763b0b66c6cd86cd8d9b04e9d1738d98d9c6cd823671b361b38d9b05b4d8e9c36c9b1bc4e829ccd8e66cc2d9a7336143b1d866ce366c399b3609d3a2e71b361b366c11b36366c366c6cd82db26d1cbb13686cda369ba414e71b31ce366c16ce3a6366c74e0a0b671d9b1386ce36ce2705acd356359a6ac26cd8d9b0b66c46a6f44e8e98da5d66b426d1f13a0ba71d384d9a6cd16cd88e9d16686ce3ce270d9c7382d9a6ac6cd3561366c6cd85b3623366c5d49b2d1cba4da1ab4d968da6d05d38e709b36366c2d9b11d4ea2a13716b3668a6b946b58b5a94d8738b66c6b584d96a3669b3616b3668a6b9416b2d53596a88
  decide +kernel

theorem part_llrlrllrllllrrlrr : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrllrllllrrlrrl part_llrlrllrllllrrlrrr

theorem part_llrlrllrllllrrlr : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllllrrlrl part_llrlrllrllllrrlrr

theorem part_llrlrllrllllrrl : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrllrllllrrll part_llrlrllrllllrrlr

theorem part_llrlrllrllllrrr : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b9c35e70e0b66c6ec761373a21b363763b09ba74413b1d85b363726c366c6d93608e6c73873639b05ce2e66c738d984e5acd688d66cd16cd89ae43996ce3670d9c6cd826e2d9a733611b34d9b0b66c4d6a5ad88273363671cc2da66c6da93636610d79c3b06bce1dc05b36376389ba7443a761ad3359873a366b078d6374e209e63e30b66c6e713721b3637389b6411cd8e6c39c7382d5cd8d9b0d9b609ce2e71b31ce36611e36370b66c4d66cd16cd886e6c64e65b38d9b0d9b608e65b362733639c2d9b104d9c731b3636705cb59b344dc8e5b49c3745ccd8e66cc26b5ac46b58b66c4da082
  decide +kernel

theorem part_llrlrllrllllrr : start.l.l.r.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrllrllllrrl part_llrlrllrllllrrr

theorem part_llrlrllrllllr : start.l.l.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrllrllllrl part_llrlrllrllllrr

theorem part_llrlrllrllll : start.l.l.r.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l.l (by decide +kernel) part_llrlrllrlllll part_llrlrllrllllr

theorem part_llrlrllrlllrl : start.l.l.r.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d9a2d6c935a3568d9a733616cd3666c26b52d6a46b52e9360b565ab598ba4e94d13666c6cd3616b5988
  decide +kernel

theorem part_llrlrllrlllrrl : start.l.l.r.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b8b59ac4d8d9b0e9d16cd366c272e91d2d6a4d82d66b169a6b1b33668ba535b168d6c5a684
  decide +kernel

theorem part_llrlrllrlllrrrl : start.l.l.r.l.r.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3a2d99b344e5d235ac5a6c3a7617336399b309b2d6b11ad3668b56b14e582d65a6ad98ba93a5353544d99b1b336616cd588d666b4b34d616b49ad4a3b1d85ce3663671b3609ce2d9a6cd11b36399b0b669ccd14d6b174a1d8ec2d9c6cd86cd8d9b04e9d17336399b308e71b31ce366173363671d30a6b4d9a2d66cd1416cd3a66c2d59a6b34d61356b16b62354d5b345d269a8ec9c731b64e3b49c16b353598d66a6b309b34d9b0b66c46a9d334e99b0b99d3135ac5ad23716609cb4d8d98d96b58a6c72d360b65a9acb511b362d6a53963598d9b3316b3668a6b4b46ad4d82d59ad62d3353513669b33616b5882
  decide +kernel

theorem part_llrlrllrlllrrrr : start.l.l.r.l.r.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae70d7382d9b1b64d86cd8db89b04ec7616ccd8d99b308d99b1b38e616d33635b49b1b309acd9a2d66cd10d7386b9c16cd8dce89b90d9b1ba76136c82763b0b66c6cc6cd8d9b046ce36639b1b382d96b35a26c6b931b8b669ccd84db48d6a5ad26c13669ccd85b34d99b082
  decide +kernel

theorem part_llrlrllrlllrrr : start.l.l.r.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrllrlllrrrl part_llrlrllrlllrrrr

theorem part_llrlrllrlllrr : start.l.l.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrllrlllrrl part_llrlrllrlllrrr

theorem part_llrlrllrlllr : start.l.l.r.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrllrlllrl part_llrlrllrlllrr

theorem part_llrlrllrlll : start.l.l.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllll part_llrlrllrlllr

theorem part_llrlrllrllrllllllllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b663a8
  decide +kernel

theorem part_llrlrllrllrlllllllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x738e98f45a6b439c738758bc4f45a0d5d2acc4d9a6a9b3635a6a13669ab1d33635a6a19ad588d69a9a6cd35a35615d54a7552a3a6798e8762e93ac5e21ccd69d8ba41ad2ba53a54d53656a9ad2ba51ad3509b3635a6b4366b4d68356ad35311e70ec3b863d169ad0e99e63a1d8bc4f168356ad13669aa6cd8d69a861b363668d69a8e71b386b4d9a0baa936699ccd8d614d69a9a9b34d68d5a85754a0
  decide +kernel

theorem part_llrlrllrllrlllllllllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d68dd60d9c6cd86e5b339c6036c6b4e8db20e9c6b66c37667206d8d9ad1b40de471b1acbb237a43c70369b46c6d8e6d06ec370dd5b21ab0d9a72d0dd3ab41b9b60738d9a074d55cb4d4d40d9cb6731cdc1ad981b669cd85b34d9b086bae48f4ba906eb0d5b8e399a6ce3980ed26d8dc2d9b1b361ab5a0366e5a741b9725b33662074cec741b3369d1b0d9b3866b4dc274d6c2d1e2b46cd39aad9a60d65d2397273866ad93623b19e27a2d03d0369b8731b6370e6c1ad91ad98d69a9a6cd35a35a0c6ce3635c7721ce0e8e9ad5910
  decide +kernel

theorem part_llrlrllrllrlllllllllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b363a3b18d6c5d5cd10d69b0e5ad86eb906cd8e8db6370ea06b635a5d90356cc36674cd1d8ce713c5a356375a1ac6e6336711ad350635ea471b1aeccdc6c236b52d6cc435e91c1d1d4d55d68b4d4d08d99b4e3617aa89ab662d0
  decide +kernel

theorem part_llrlrllrllrlllllllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_llrlrllrllrlllllllllrrl part_llrlrllrllrlllllllllrrr

theorem part_llrlrllrllrlllllllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_llrlrllrllrlllllllllrl part_llrlrllrllrlllllllllrr

theorem part_llrlrllrllrlllllllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l (by decide +kernel) part_llrlrllrllrllllllllll part_llrlrllrllrlllllllllr

theorem part_llrlrllrllrllllllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x79e0f38399b1ccd84db1d361b636c1b8db0db1e36074e36376271d307666a9ad35980e716d8dc369c36c6e1b6370356cd072d69ccd0f1c6d40d65b4dc3698db1b86d360d6c86ad92e71a6b8e39861b66c36b60d96732d0ed1d8750e6cd86d9b0746d3b083b87c1ce398e71cc278db90db1d360dce1e36c0e5d27a1d386cb637710da780ed359a8d9b3601acdb1b61b63706d8db0db1b607334e71b03b3358d99b30738d5a6ccd01b35a36c6d86d8d86d8db0db1b07334e71cc0e5c96e36d4371c36c6d86e3b035d303b4761ccb4dc5a1e38d966cb06d6c36d0d56ac3b1e1d00d9a6a7a4ce54d9a0
  decide +kernel

theorem part_llrlrllrllrllllllll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.l (by decide +kernel) part_llrlrllrllrlllllllll part_llrlrllrllrllllllllr

theorem part_llrlrllrllrlllllllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b64b4d33a669b38e616ba989ab668b474ac3aa9556b4ccd9a9ac2baa53a953550
  decide +kernel

theorem part_llrlrllrllrlllllllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d8ceb1727a2d1b365a26b4eb172366c43a66b4d4d4d69ad1aa0d9b361b66c1ad353954f45a6b46cb4e521b66c3ad835ab30365b26d91ab2d9a9a26ad4da8e91b2d93669365b26cd88ea4d599ad4d510eb4d93661d69a9b307633b1789ad1e336589ad3b1723a67310e66b4d4d535a6b46cd2073359a6cc4e66ad48db26c9b646b353359ad1ac26d3536a3aa40
  decide +kernel

theorem part_llrlrllrllrlllllllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x74e370f836c6b4b46d3686e35c6c369b40e793a1cec61b1ad59ad28ea39ab4d1b6680ecd86eb06cdae66738d806b636366d660764cd9bce3603a71b36b406bd238d8d7591d696b6486e381b4da3636c73a0dd1b1bc351b34d686dd0db0e71b340e9ab56a6036c761e386cb9986d8e8db1c35d21b8dc39c371b87360d6c8d6cc6ad4cd66b46b060f4e36c3c781cb731b61b07339b0e70d9b51b596b486e3b073639ab5b0371b603c719ce39c31b3369a35a72d1ab1cd8da366a01ae71ce0d99d3398371cd86cd86ce34d9c73073398d9a6c6cd83d500
  decide +kernel

theorem part_llrlrllrllrlllllllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_llrlrllrllrlllllllrlrl part_llrlrllrllrlllllllrlrr

theorem part_llrlrllrllrlllllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.l.l.l.l.l.l.r.l (by decide +kernel) part_llrlrllrllrlllllllrll part_llrlrllrllrlllllllrlr
