module

public import PeakReview.Proofs.MixM4.Part0077

/-! Mixed root 4, leaves 1532014 through 1551507 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllllllllrrrrrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d9b0e70ee1c36ccd98d87366c1b3635a363669b31b0369d171b4e2c78e3c706ada2d8d69ad916d8371d380d66c6b4d86cd8d66c1ad399a35b1b36039c731ce1b66c39c39c1b4db0cd8f1a78c35a6ccd9871b38bc1d3670e606d36366c1ad3668d9b1b36035b661ad86c765a8eb3431e38d8e71ad8d9b01b333669a359ac6ccd9a06cd8d9b0d8db46d86c399b1ce360d6cc6b47680
  decide +kernel

theorem part_lrrrllllllllllrrrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrllllllllllrrrrrrrll part_lrrrllllllllllrrrrrrrlr

theorem part_lrrrllllllllllrrrrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad9b1b360b59b6684ecd85d5a235a35b34d856d99b0a7662ba94366c6cd8731b66c3986ccd9b1b360d5a6cd8d9a06e99b06cd8d8d8d9b1b31b0d6cd1ab66c6cd02d9b035b661ad8758eb05c7598bb135a31b66c36366c3666cd8d9b06b4d83ad0d9a6b1b1b58d86b66c6cd835b6605ad80e5729b472b5361ad99a8cdacd463968d6b15b59a8a6cd41cad4da356a6c36b46d86c66d68b6c4d68c0
  decide +kernel

theorem part_lrrrllllllllllrrrrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x765a36ccd90d3a7586366c6cd87386d9b0d86ccd9b1b360d66d981b3636639b360d9b1b346c36b4d686d99b300d9ac6cd61b399a367336036ccd986b666cc1b1d968ecb431e70ec3669b1ad360d9b1b361b1b66c361ad69ad0d9b6601b368dac6d60399c9b1cce4d86b635b0d8d9a35b3351b686c6cd06b4d8d69b0db1b61b19b68db0d8c0
  decide +kernel

theorem part_lrrrllllllllllrrrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrllllllllllrrrrrrrrl part_lrrrllllllllllrrrrrrrrr

theorem part_lrrrllllllllllrrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrllllllllllrrrrrrrl part_lrrrllllllllllrrrrrrrr

theorem part_lrrrllllllllllrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrllllllllllrrrrrrl part_lrrrllllllllllrrrrrrr

theorem part_lrrrllllllllllrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrllllllllllrrrrrl part_lrrrllllllllllrrrrrr

theorem part_lrrrllllllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrllllllllllrrrrl part_lrrrllllllllllrrrrr

theorem part_lrrrllllllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllllllllrrrl part_lrrrllllllllllrrrr

theorem part_lrrrllllllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllllllllrrl part_lrrrllllllllllrrr

theorem part_lrrrllllllllllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllllllrl part_lrrrllllllllllrr

theorem part_lrrrllllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlllllllllll part_lrrrllllllllllr

theorem part_lrrrlllllllllrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllllrlrllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1da3ad0e7a0b738e136b61b5b075a3ad41763b0e708eb475a1da3b416e71b09b5a3b0eb51d682ec7878f04371b17278ed0de0b71b8478ec39c2ecc4ec761d8f05ce39c20e66d8e86cec61ace785a3ce85c9d335b1b360bce840c
  decide +kernel

theorem part_lrrrlllllllllrlrlllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrlllllllllrlrlllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1e8eb656a0e782f1ea1b84e71ce1dad8713e28ed8e279906ce639c74e05b5b0dcace5683c6db023c7a172735cc369b360bc7a10dab4d9b16ce21b569aae41eb0f4176b43ad35a0f1dac09d69b46d313ccd88eb4d98d6689d71b10eb2da4765a5ad883ab51d572874ea0b6ad366c5a1b5a6d8b41d66ad0eb4d6811d38db1d0b74ec1399d6386cd86b358d6866d38d9b1acd820
  decide +kernel

theorem part_lrrrlllllllllrlrlllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b59ad8b90d6b4e96836e5686d66ce2d902dad686d66b07a3b5a04f62791e4f21e4e8f2741ec53ca3d32750ece39c275b11d9a6b613b36205d3a3a743a71d3839c74e1d3a3a7408e5b474bb11ada1ad2d9b0e678c5d8cec708d6d1b4b5b1035ad35a1b59ac1b65a6b62d0dcb4e96816d9ac36cd83ab5a1d66b409d3a39d0e71ce0eb9c2791d6cd84f621e93a3d49e902e71ce1ccd874e8e9d0e9d1d3a0474e36974a3b0d9b1ad8733a62d9b1474e3697280
  decide +kernel

theorem part_lrrrlllllllllrlrlllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrlllllllllrlrlllrrl part_lrrrlllllllllrlrlllrrr

theorem part_lrrrlllllllllrlrlllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrlllllllllrlrlllrl part_lrrrlllllllllrlrlllrr

theorem part_lrrrlllllllllrlrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.l (by decide +kernel) part_lrrrlllllllllrlrllll part_lrrrlllllllllrlrlllr

theorem part_lrrrlllllllllrlrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x792e93c76b073c173c3708dcda361771c26d6b436b3583d1dad02ed875b078f410d69b32d9472e4e78696e3620d72d1b366b51d81b39c5a35a738d8b7103359b8d8b91e4ba39c6e17486d5a359b32d05b58d6b0eb1ad56a08
  decide +kernel

theorem part_lrrrlllllllllrlrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrlllllllllrlrlll part_lrrrlllllllllrlrllr

theorem part_lrrrlllllllllrlrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b4d99728e5a6e362d9b10da9ad5a0db1ad68736c0b6a6ad95a1cd85cec3d08de1b16e3626cd8d9b0d9b360b66cd86d846cd61b6c36b5683c7a0bc7687384e71ce1d3a3a741b3639c738173398e71ce0d9b1cce608e5a6ed0b906ce2e536c65ca35b0de1b16e3626cd8d9cc366b60b6e1b11ace5a066cd8b4d9c5b388e786e17926e36b60de0b786c4359ab1b32d36716ce20e9ad61cd6c08
  decide +kernel

theorem part_lrrrlllllllllrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllllllllrlrll part_lrrrlllllllllrlrlr

theorem part_lrrrlllllllllrlrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82e366c6cd86cd8d9b058d9a6c6cd8d9cc171b34d8d9b1b360b0d99b1b36366c166ccd8d9b1b360b1b2d9b1b30b35b36366160e66c6cd874e8e9d0e71ce05da741b36366c39c738738e60bc86ad4d58d66c3671ce1ce3982ed3a0d9b1b361ce398d9b05e606cd8d9b0e71cc6cd82f30d9b1b361b36366c16366c6cd86cd8d9b05e61b36366c366c6cd82c0cd9b1b361b36366c166cd8d9b0d69ad0a6cd36366c6cd82cd9a6b1b36366c146cd36366c6cd82b669ac6b358535b3635856ad9a6b0a1b36366c366c6cd82e67384d9b1b361b358d9ac16cd3668d9b08e99b63a0d9b1b361b36366c16ce709b36366c366c6cd82d69ad1b3611b3b1818
  decide +kernel

theorem part_lrrrlllllllllrlrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c36c6cd82d9a73c1366c6cd86cd68d9ac16cd8d9b0d9b1b3608e66b63a0d9b1b361b36366c16b3989b363668d9b1b360b66c6cd86cd8d9b046cec60e786e173c3626ce70e66c36c6ce982d9b1b361b36c11ccd672e51b6076c3b0f1da0bc761cf04d9b1b361cce98e66c16cd8d9b0d9b1b3608ec66b95a8ec033667616aec46b4d9a2d7446cce8b57236cd86c5ac86d98bca3c761cf05b6708dce3705ad9c4738ec760b6b6105e9d08
  decide +kernel

theorem part_lrrrlllllllllrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlllllllllrlrrll part_lrrrlllllllllrlrrlr

theorem part_lrrrlllllllllrlrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0db1b360b35b1b361cda16366c6cd86cd8d9b059b36366c366c6cd82c366c6cd86cd8d9b059b36366c35a6b42c6cd8d9b0d9b1b360b366c6cd86cd8d9b050e71b16cd89b36366b0d9ad82da6cd86da11cce6c6c1e3b0e782e71b84d9ac6cd61b358d9ac16cd8d9b0d69ad08ec673363b00c
  decide +kernel

theorem part_lrrrlllllllllrlrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36359b0d9cc6ce60bce0d9b1b361b36366c170d59cc6cd86b3972359cb905da741b36366c366b1b3960ba0d9b1b361b36366c17986cd8d9b0d9b1b360b1b3b1d83b19b0d9b1b360bcc366c6cd86cd8d9b058367387339c1b6367305e36d83782733568e71b38b9c4366c738d682d9b1ce3986cd8d9b0478d8e35b1b361b1da360738e9c39c7383674e1d38f2740b6b61b5b07a36d604e71adb0b5b11ccecc5d8874e39723c9d1b362e417336366c39c73874e39c08e9c6b4761b3635b0e5b48e9c6d00c
  decide +kernel

theorem part_lrrrlllllllllrlrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlllllllllrlrrrll part_lrrrlllllllllrlrrrlr

theorem part_lrrrlllllllllrlrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e362d9b135ac6cd61cda85b4d6c36c235b363836c6cd873685ce3709b358d9ac35ac6cd60b66c6cd86d366c11cce66d1d80d99729cd8d8b6711ae5a1b8d8b67136c6ce61cd85cf0d88d678b40ce971cd8dc2da46b70b5a8d9a78dc16b6c21acd9c5a396738d8bc905b9d08
  decide +kernel

theorem part_lrrrlllllllllrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllllllrlrrrl part_lrrrlllllllllrlrrrr

theorem part_lrrrlllllllllrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllllllllrlrrl part_lrrrlllllllllrlrrr

theorem part_lrrrlllllllllrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlllllllllrlrl part_lrrrlllllllllrlrr

theorem part_lrrrlllllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlllllllllrll part_lrrrlllllllllrlr

theorem part_lrrrlllllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllllrrrllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_lrrrlllllllllrrrlllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d5b28eb9436ad3665b3883d1e82d6ca6adc51e5357286ad9b197363c235a6cd8cb5b1d107636c3a75063c65b335b0db1b0d0ead9a455d99b24db33522a72ad950
  decide +kernel

theorem part_lrrrlllllllllrrrlllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad35c8d9ae90d9acd60d9acb64d9725b36621d682d5ad1ad686b6b0d7581cd8db06d6c96d9c236b64bb34e10e9d063671c6d8b1ad4d8d8d9ce16ca0
  decide +kernel

theorem part_lrrrlllllllllrrrlllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab6936665ab98c35b29d8b59b38e7060d56a9d2db490e6ccb671b1b846d5ca833669a5ab6631b334b59b1ad06cd8d8b5b38d9c1366c5b366c365b206ccd2d9c72c3665b38cd606ab66c6cd86cd86355b334d9b0c35b2a6b5418da6d1b472e46b935c8d68d9b616c83a78b59cce70474d6b5b086b4ec5e6688d9cbac41b65cce70db08dadb1d10db32e71ad86e11b9973398d9ce0816cadcce6135d688d75a26ba4357589ad66ad06ba4d6b580d73366c36ce09ad66b1ad9a11adb31d135ad8ec21ad9b1b46cd8d84d6b34d9b1b08d6ce36366c6cd826d69b34d9a10274e3670e7178b90d69b46b4d86e8db60de0bb1ad85d63ad080
  decide +kernel

theorem part_lrrrlllllllllrrrlllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlllllllllrrrlllrrl part_lrrrlllllllllrrrlllrrr

theorem part_lrrrlllllllllrrrlllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlllllllllrrrlllrl part_lrrrlllllllllrrrlllrr

theorem part_lrrrlllllllllrrrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lrrrlllllllllrrrllll part_lrrrlllllllllrrrlllr

theorem part_lrrrlllllllllrrrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6e6718b6b53686d6a1e8f4136b6385b69d0db53683b1e9d0235ce36c3616d7236b90dad35a0ed6876823a5b38c9cb950db38d61b69b41b95b06b564d6a0c
  decide +kernel

theorem part_lrrrlllllllllrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lrrrlllllllllrrrlll part_lrrrlllllllllrrrllr

theorem part_lrrrlllllllllrrrlrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cce639c73835b1b3982f1b5b06f04e67386cd8da6c1b36399ce05b3639c6ce0d69b3608d678b43a9d1ad93a1db13b2395cd7309ab7841ce39c3ca751db193ca05b66b0e6b4da745cc83b61b572b409cae4d5a35c9b4369b1739b431b38b7846ce2db618d996e20e9c6d361ab6d1935e3235ada326ec710335a6c6d361b32e4d7235726b90738e70da9d1b94da061b5ad0d6d88dd86c36972d3c5a1ad8b99b3846d9ac35ad880dc6c5b389b366c36c2d9b361c46cd61d6c3b4370bc76c1bc139c7386d36a1b3616cd8e71b360d69b3608d5a732de1034
  decide +kernel

theorem part_lrrrlllllllllrrrlrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ce369b0e9ab439c7382e6cd86e359ab41b68db3604da6c72e46ad398734e6869b36366c3569ab46d368399cc6cd8d9b030db1b1b5b0d86b68da36cd86e40d6c9b2b64764e5721ab69367196b4c1d4ea3a9d419b36368d86b4d8cb4d69b1c5b36360d9b361d85a6cd68db0b66c6c0e71ce1d8ec1b3616ccd873398ec6c36722d9b1b1b0356a6ad46ad4d5a0d4d9b1ad1ada039e1b16cd8e70d89ad1d8ab9c54d6a0d4
  decide +kernel

theorem part_lrrrlllllllllrrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllllllrrrlrll part_lrrrlllllllllrrrlrlr

theorem part_lrrrlllllllllrrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce32ec93ad61da87385e8ed60e78236ce316d6a6d0dad43d1c235b29ad4359ab46d66c1b4da0ce5c9cf0dc2dc6c47662f24ed46d6b41cf05e3d0e7086b395a8d69b2b6641ad6359b8b435b1acd5a04
  decide +kernel

theorem part_lrrrlllllllllrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrlllllllllrrrlrl part_lrrrlllllllllrrrlrr

theorem part_lrrrlllllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlllllllllrrrll part_lrrrlllllllllrrrlr

theorem part_lrrrlllllllllrrrrllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cc
  decide +kernel

theorem part_lrrrlllllllllrrrrlllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad362e8d9b1635b171ad8b0d6c59ad2c74b3960d996cd86ae46ccb59ac356b606ab5a35b60d56d1aec03369c6cd6366c0d66b1acd61acd4d5a86b9368d69b435d1d1ae8e05cb5b1ad80ea59d8b1b8d61acd4e61ad35a2e66cd8da0d69b16b6c0d699b36366c1c6cd8bb30359a5d1b362e8766638e97019b63a366b1b36072cd4d5a8d5a9b0d5d86ba1ae8d706b8d6359ac0ce66cd8d6c0356a6ad46ac6cb6365b0d8672d91ab53568d66c359c7386ccd82ed3a06cd6c6b60d9b8365b1b2d86ac3396cc366c6ce986b358d668d5a9b05d6c6d00
  decide +kernel

theorem part_lrrrlllllllllrrrrlllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6d8ce9d0e71b0d5a9cc6cd833b4e0d9d3a1b361acd8d9b05e60e71b1ac6cd6c6b60d6c6763a06769c1b36358d9ad8c6ce9d02f20d99b1b36366c1791b336366c6cd82e1acb6367385b3623a3666cd8d9a160
  decide +kernel

theorem part_lrrrlllllllllrrrrlllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlllllllllrrrrlllrl part_lrrrlllllllllrrrrlllrr

theorem part_lrrrlllllllllrrrrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlllllllllrrrrllll part_lrrrlllllllllrrrrlllr

theorem part_lrrrlllllllllrrrrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6d35b0e76436359c6c3365b30db1b61d3a1ce361ace58e6366b635b019ad9b1ad80da6d873c85ad1b366c66c2d646b6474e8d8d98d9b3363666c1ad8d6c3a76033ad8da0366c66cd85d1acd6363716c8e0d696b174758ba1ad36359ac2eb0db361741ad2ce961b332d9c6c366696ce33583566b066cd8e35a6c1d2cecb43b25d1d9b0359c366c6c6b16cccd986cb66c3ab41aacdc0d4d9b1c6b4d81ab2acd9560d94
  decide +kernel

theorem part_lrrrlllllllllrrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlllllllllrrrrlll part_lrrrlllllllllrrrrllr

theorem part_lrrrlllllllllrrrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd5a8d5a6ad0d9b1b360bce0d9b1b361b36366c170d5a9b1b361acd6359a356a6ad05da706b36366c366c6cd82f20d9b1b361b36366c1791b36366c366c6cd82e1b363663569b1b360bc8d9b1b346cd8d9b05c0db61b5b078ed81768db60e782738f1e0d9c7383a747c4e874e8f27902e71d38738e706ce9d0e9c793a046cd8d8d6b1b361b62db1474da3974a0735b0db43b4782db61b5a1db0dad604e71cc6b1d93ad0e616cd8d9b0e9d1d3a1ce39c08e5a761ad8e36958e672b4034
  decide +kernel

theorem part_lrrrlllllllllrrrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab5356a35636b1b433a5c8d5a6ad46ad4da1b398d9acd605ae9d0366b4e5b06b4e86cb3a70d5866d2d986b5363674ec0d659aac764e3586b35356a0ce5ad8da0366c6c6ad4d85d1b36363566c336839c6e1b687a3c16ad355ac35c6adb03559aac3a76474e831ad36a6c6c72e906e2ad9536a0d4
  decide +kernel

theorem part_lrrrlllllllllrrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllllllrrrrlrl part_lrrrlllllllllrrrrlrr

theorem part_lrrrlllllllllrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlllllllllrrrrll part_lrrrlllllllllrrrrlr

theorem part_lrrrlllllllllrrrrrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8
  decide +kernel

theorem part_lrrrlllllllllrrrrrllrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ccb6c395b0d9b1b616b37306d362d6e0369b16d86ce2ec1b36398bac35a6c5d03727472b935c86ae4d68d9c5acd5b21b32ec40cdb1ad86b58d9ad035c71abb0d706ae35c3571ac1d3a3c9d0e9d1ae935c8174e36c6b6036669b3366175a6c1b334d9a2ecc1d9b42ec35ad1706b6668ba35ad170e9c752c1ad98d8b6cd86c369c5b5b0d836c716cd6361b4e2da6c0d99b1ad16b6368da1ad35a2da71b06cd8d9b0b669b36366c0d69b16cdad0066cd8d6c366c6b3581ad362e8d9b170d6c5c6ab0d6c59ad8b1d8b3583665a6ac6ada6c35cd81b32d9b0d6b60d5ad86bb00cda746cd8d9b00
  decide +kernel

theorem part_lrrrlllllllllrrrrrllrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ce356e1ad8356c6b86d8e2d9b0d95cd80e71ce1d38d69d02e9d86d6c0e71ce1ce35b1b81b398e71ce05b8d83959cac6acd61ad98da2de0d6cc6d16e0d9c5c6ce2e06cd8d9b0e5672b1ab9c36e019d35b0db1b3606b34d68da716c6ccb1cacd583671ce1b36366c0cdb4735b00
  decide +kernel

theorem part_lrrrlllllllllrrrrrllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlllllllllrrrrrllrll part_lrrrlllllllllrrrrrllrlr

theorem part_lrrrlllllllllrrrrrllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cb354e9c78b0e59cb1b8d83671b36366ce0cd61cacd63666cd8d6871ab80ce9c6d8d6c0d5a6b351ab5356a1cce70e71acd8172e9d80ed86c6b6368d8d9a6b1b06cd358d8d9b0d6cd8d9b06adb301b5a335636ce1cd9c0eb1c762c6d9b0dad8066ccd9b1b3606cd8e70e66b36366c0d59b1ce4e61acd6366c0cd6b635b00d9a9cc6cd6c6b606ccb8d58ecc71e668c3966b1b3a60673366c6b606ad4e6366c359b1d9b0b1ab4e960bb4e81ad8d6c3b31d983b31d86c371cc7a38733669b1b36035d69b035b19d8ec1d8ec361d33539c39a9cc19da700
  decide +kernel

theorem part_lrrrlllllllllrrrrrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlllllllllrrrrrllrl part_lrrrlllllllllrrrrrllrr

theorem part_lrrrlllllllllrrrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlllllllllrrrrrlll part_lrrrlllllllllrrrrrllr

theorem part_lrrrlllllllllrrrrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4d8e70
  decide +kernel

theorem part_lrrrlllllllllrrrrrlrrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad9b0ecb670356cd8d9b05b3366c6cd80e9d8e39c1d968ed680ec9f21b66730366c6c6b616cd8d8db06cd8d8d9b0eccd8c1b2ad94d57503666359ac6c6b4d6836666cd8d9b05ad9b1b3606ccd366c6cd82d6b63681da63d683b2d1ec076668bad383b336617660e9b3a70753d01b3366c35b30b66c6cd86d0d99b361ad985b36366c360d9b1b361b36366c1d6b1d06b64da2d66cd1b66c0366c6c73345b3636366c1b36366c3666cc2d9b1ad86b66c06cd8d399b0eb4d3583666cc6cb6616cd35a366c6cd801b346cd8d9b0d66b46b4d680
  decide +kernel

theorem part_lrrrlllllllllrrrrrlrrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3636362e6730d9b1b361cd85b3a760366c6c6cd85ce38d9c1b36366366c6cd82db1b1ad8d9b00d9b1b1b3616ae61b2d9b0b5b20d95b26cd8d2d9b1b06ab5355b2835366b46c6b4da0d9b1b16cdc1b6362d9b81b36366c366d0b99a738d9c0d9b31b61733a6d806cd8d9b0d9ac2d74e8366cc6d85ae7035a66b4d685ad9c7306ccd3666cc2ed38072bb135c8d9b1c5b689b38b710d996cd86ccb91b34d8b66c6c74b435a6c5ad9b0e5d2019ad6366c359cb46b39680
  decide +kernel

theorem part_lrrrlllllllllrrrrrlrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlllllllllrrrrrlrrlll part_lrrrlllllllllrrrrrlrrllr

theorem part_lrrrlllllllllrrrrrlrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ccd98d6cc2de0d96cc6d16e0db361e1b5a38366726cd8d9b05cda35b1b3606ccd98d99b360b71b35b01d9b0edb036ccd91dc03a65b6361caf1b06b4d9b0db360cd9b361b186ccd8e2d6c6c6c35b31b45b4d9b0d8366c6c6cd8791b36366c366c6cd83c80e9b46e0d9b1b361b36366b035b31d16c6d38b86d9b0e39586ccd98d99b360b9cda0d99b361ad985b6c0dad35a1f06b6c8bc06b3635b31b19b836c9c5b5b0d86d38b6d1b06cd8d9b0d8e395e3601b386b6366c366c6cd80
  decide +kernel

theorem part_lrrrlllllllllrrrrrlrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b6362e71b0d9c5b360d9ad1b616e636ce06b6638b71b680d9b361b61738db60736362d9ba06cd8d9b0d69b360b9c7386cd8d9b0366c6cd86cd985b4ec35b1ad803569ad1cad35686ab9395c8d99969b4e2e40e4d6c6cd61b36359ac0e57361adc1b638b9b0e65b81b38b66c3656d8366b46cd85cce637381ad8d8b9c6e80738da6c35c9d1cae4e56819b635b0d6c6cd80
  decide +kernel

theorem part_lrrrlllllllllrrrrrlrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlllllllllrrrrrlrrlrl part_lrrrlllllllllrrrrrlrrlrr

theorem part_lrrrlllllllllrrrrrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlllllllllrrrrrlrrll part_lrrrlllllllllrrrrrlrrlr
