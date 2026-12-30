module

public import PeakReview.Proofs.MixM1.Part0035

/-! Mixed root 1, leaves 706413 through 726037 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrlrlrlllrlrllrrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ee1d87336738c361e63cc3738ce61ce36738c03763b0d9b0ec761b8d80dd87c3c1cf61ec0770ed366c0ec79b03b36366c366c780ed3876731d39c0770eb367301d9b19b360ecd83ad8cd9b18799cc01e70ec366c3cc79878d83c77073c1ec366c66d8c1d8ecd60f1db03d1b363b0d9b1c00f63a7338e6730376607a71b366cc361ccd6ccd86d99ac01f4e0f0d99b361e6c783cd8ec6b01e6c63b360ecd8cd98766c074ee3c0f363c1d9b00e9d878d86e8f1c1e70ece399ce03b1d9b380ece3367187a71d8e07699b630f603b1d9ce1b39c0763ae8d74076719b630f8ce60f6336c61ed36c000
  decide +kernel

theorem part_llrrrlrlrlllrlrllrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llrrrlrlrlllrlrllrrl part_llrrrlrlrlllrlrllrrr

theorem part_llrrrlrlrlllrlrllr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r (by decide +kernel) part_llrrrlrlrlllrlrllrl part_llrrrlrlrlllrlrllrr

theorem part_llrrrlrlrlllrlrll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l (by decide +kernel) part_llrrrlrlrlllrlrlll part_llrrrlrlrlllrlrllr

theorem part_llrrrlrlrlllrlrlrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cdb366c366cd81b66cd86b6700db5b361adce1c0dae70dce00d99b1cb5363660d9b361b37386c1b363c69b4366c763663c6c81b366c35b38366c6cd1b36369b406d9b1b361b36366c0e71cd9b0d878f0d9acd61b366b01b34d6366c6cd036cd8d6366c6cd81b366c366e70d83599b34d601af3879c0de70f30366c76399ad839a86e70d8e99b035ce1bcc706cd8da9b0d9b1b360366c7636636c86cd8ec6cc73581b37386e70639d8db0c39d1b33998738d99b306cd836cd86b66c3ce0c7373879c18763b0d9b19b36366c0f1e1b363366c60e786c06d9c6cd86cd8d9b03b1d86cd66cc361d3a366ccd986cd99b301b36358d9b1b36006ccd3669ac0
  decide +kernel

theorem part_llrrrlrlrlllrlrlrrll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b52b36366359b34566b1d2b360
  decide +kernel

theorem part_llrrrlrlrlllrlrlrrlrll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7635ae35c0e6cd9b03ccce71c1e33a7474eb01d9cc3738787603b1db1ae60735b360799c73383d8ecc3cc76603cce61e339d1d3a00e5d8eb0f31d981cd8ced4d5b34078e39c738366c6cd86d8d877406d8ec36719b38d9c0f535ac1e6c1dc3b01f31d9a1e63b3603d99b361ab66c035ce39d81cd8f0eb58ecc035e274d66cd86ccd9b03a6b4cd9a6cd80ed636b41d9ab0036dc1b70766c3b1d870eb61d8ec306dce0db60ecd61e63c3b0766c3b1d860738d9b361b366c0e71b3366cd80f1e1b0dce1b6c1b363a366c7606db0db60dc6cd8e81e38d83a6761ce366c39b60f3a0738ce71b361b366c186d8f0d9e1b3836d86db06cd8ec366c7603ce877073c00
  decide +kernel

theorem part_llrrrlrlrlllrlrlrrlrlr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ce35b33661b666b0366d66b67036b36035b361b6706e361bc8799ce1cce7036d878763b30e9d9a03cce61b9c3ce0e9d1ce8079c3b0e719b30ed1e1b360ece70d7381ad9c7668733ac07746e83d19ba8dc00d9b66c361b36cd86d9b01b363acd61d8ec3a1d9b0ec7618366c766c3b1c6cd83b3874e300
  decide +kernel

theorem part_llrrrlrlrlllrlrlrrlrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llrrrlrlrlllrlrlrrlrll part_llrrrlrlrlllrlrlrrlrlr

theorem part_llrrrlrlrlllrlrlrrlrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x798ec39c6cd86c3b1d1b366cc366cd80ec6ce6d0739b606d99ccc3b1d86b60ece61d3a307635b63b039ae7037338e66ce06e63738399d3a81e6730ec761b3600ec761b361ce366c1b70d8eb61ce31e8dc437706c766cc3b1d863b361d3a300ec6cd6b078e6d06d9b0ec761c36b61d3a3076399acd7039b366c0dce339c61b9c3c3b0766c3b1d87806cd9b361b366c0d9acd9b360399b0ec786cd8cdb1c1d8ed0d9b36306cd839c6ce9d0738d9b0e6c3b0738f0d9b361b366c1c1e33671cc36d86db06cd8e366c740ec787301d3a366c6cd86cd8d9b037386e7074e8d9ce30dc1b9d0dce83b1d86ce3366c61cf0d9b36301b363668d9b1b3600
  decide +kernel

theorem part_llrrrlrlrlllrlrlrrlr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llrrrlrlrlllrlrlrrlrl part_llrrrlrlrlllrlrlrrlrr

theorem part_llrrrlrlrlllrlrlrrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llrrrlrlrlllrlrlrrll part_llrrrlrlrlllrlrlrrlr

theorem part_llrrrlrlrlllrlrlrrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x79c3cc3a71e70f38366c3ce1d86cd81ce3cc71b361d8e8d9b00e71ce3b1d86cd874e366cd986c0d74e366c399b3600d6b16b529b1acc6cd399a2d66cd14da5d28da974a6c0
  decide +kernel

theorem part_llrrrlrlrlllrlrlrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llrrrlrlrlllrlrlrrl part_llrrrlrlrlllrlrlrrr

theorem part_llrrrlrlrlllrlrlr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.r (by decide +kernel) part_llrrrlrlrlllrlrlrl part_llrrrlrlrlllrlrlrr

theorem part_llrrrlrlrlllrlrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l (by decide +kernel) part_llrrrlrlrlllrlrll part_llrrrlrlrlllrlrlr

theorem part_llrrrlrlrlllrlrrll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ec760f63b03b1d86cd8cd9b1c1d3b0d9b19b36303d8ec1ec760763cc366c6cd86cd8d9b03b1d86cd8e366c74036a59a6a6cd3666c2d6b3135a9723a59a0f3363671b381db1b0ed8db03566cd341d9a73360f3879c1ad506d9b1ac6cd8d9a0db1b1b361b636c366c1aad9a6836b34d9b1ac1ce366c3c71b360d6a06cd8d9b0d9b1b360e71cb1b9c3738358763663c7237386e706cd03ccd98d9c6cd81b6c6c36d8db03599b34d603a71b36366c369b1b93606e70dce0db61b70373b06e7078ee0e6d80d9a6b1b2cd636681ce366c6cd1b36366c0db86c6cd86e70dce0de1b06b33669806ae95a60
  decide +kernel

theorem part_llrrrlrlrlllrlrrlrll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab2d6b169d29a8
  decide +kernel

theorem part_llrrrlrlrlllrlrrlrlrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b363b1b36c1e36c0de1b8770d6cd9c0ec6ce6c03acd987638d6c1d9b0e9d186b670d9acd98366c66c1d9cc738d9c0e66ce9d03b398763c366c0d9b3366c1b370ec3c700ecd8d9b0d9b1b360738db361b0e71b366c39b360366c6cd1b36366c03d1738dc4db2365b35b09cb710f358733686cd8db446ccdb1b84dc5b4d9b081ad9c3b1e66cd80f4f20da6b6166d8b1b361ce6370b58d9ce163671b01ec760fb03726c6b64dc8738dc4db2365cd6c272dc40d6cd87366c1dc3b35b03b1ae6d01b39e1b360ec7670770ed35b006e2ce58d68da6b6166d8b1b3600
  decide +kernel

theorem part_llrrrlrlrlllrlrrlrlrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x766c6cd86cd8d9b0366e70d86cdce1b9c06cd8d6366c6cd03b363668d9b1b3606cd9b0d9b9c360d69a6cd8d603b8786cd8dc9b0d6c9b472dc4d6c81b9c37360ec76c1e3b80e738e7074f30ec79b40365c9a9ac6da2d6c4d9635a59a0763cc366c6cd1b363726c0dce1b1b70db81b9c37383c761cdb01acce5a6a6b00
  decide +kernel

theorem part_llrrrlrlrlllrlrrlrlr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrrrlrlrlllrlrrlrlrl part_llrrrlrlrlllrlrrlrlrr

theorem part_llrrrlrlrlllrlrrlrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrrrlrlrlllrlrrlrll part_llrrrlrlrlllrlrrlrlr

theorem part_llrrrlrlrlllrlrrlrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d6cd86b6e1b036b9c35b36035ce1ce706cd8db0d9b1e7181ad9c35cd8366c6c6cd8da03af386e7035e70dce01d9b361b37386c06e70f4e0d9b1d8ed43c781bc370eda1d66cc1dc3ad80367386ce706cd8e72c366c763d0f1803599b363585ad649ad4b91d2b46cd8d9a366c6d360b669a72e4d8d9a136669b33616ad6623596cd345b49b52c0
  decide +kernel

theorem part_llrrrlrlrlllrlrrlr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_llrrrlrlrlllrlrrlrl part_llrrrlrlrlllrlrrlrr

theorem part_llrrrlrlrlllrlrrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_llrrrlrlrlllrlrrll part_llrrrlrlrlllrlrrlr

theorem part_llrrrlrlrlllrlrrrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b6d8dce06ec6d80db5ce1b9c0db9c3738036669b335836c6e706cd8d366c6cd81b63730d9b19b36341d99b335837386e706d43ad986d8ec381ae70dd8e0d9b1b361b36366c0d7386e706cd8d366c6cd80ece358d9b1b3606cdb1b0db9c37380d59b34d41d9a6ce35836ce1b6c6c1ad5806ad99a0
  decide +kernel

theorem part_llrrrlrlrlllrlrrrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74ec366cd9b0d9b3606cd9b361b366c0371b9c6cd873366c0db366c366cd803696d26c6cc6ad68b59ad1358e5c9b0366cd86cd9b06cd8d9b0d9b1cd3606cd9b0d9b360d9b1b26cd8d9b01b66c6cd1b36366c0d9b9c361b37386e701accd9a6b03b334d9b1b341b366c366e70d835acc07337386c366d9b0dcd80d9b1d8d8f1a1b8d8ee1b35b07636740366cd86cd9b06cd8d9b0d9b1e34e680dc6c763939a1bc3783b61b3687636701b9c373835b19c8d9b3586cd9ac1ad0db361d8ec31b5b0ec76186e3666cc371b33660d9a06d9b1b346cd8d9b0366e70d8738dcd86e6c06cd34d9b1ad006b335a959b1ac0
  decide +kernel

theorem part_llrrrlrlrlllrlrrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_llrrrlrlrlllrlrrrl part_llrrrlrlrlllrlrrrr

theorem part_llrrrlrlrlllrlrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llrrrlrlrlllrlrrl part_llrrrlrlrlllrlrrr

theorem part_llrrrlrlrlllrlr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llrrrlrlrlllrlrl part_llrrrlrlrlllrlrr

theorem part_llrrrlrlrlllrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_llrrrlrlrlllrll part_llrrrlrlrlllrlr

theorem part_llrrrlrlrlllrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3366c3666cd8369b46bb1d84dce21b4da35d8ec26e9d10366cd86cd9b06d36399369b1b64da03b34d9a1e70ec3ce366c39c6cd81ae66738d9b00f38761e71b361ce39b03738d9b0e71b3600d99b341d6a366d6cd86cd9b036cd606bb366c35b3606d6ce1ad9c01ad603719b361b63366c1b4da35d8ec26e9d10db26d1af387984dd8ec206cd9b0d9b360da6c6d93686d3637389b501d9a6ccd0f63c1e9d079c6cd8738d9b0366cd8d9b0e6c6cd80798f383ce366c39c73606e71b361ce366c01b34d99a0ead61ccdccd9b0d9b3606d99b366c0366d9b361b366c0db366c366cd80356b00e8
  decide +kernel

theorem part_llrrrlrlrlllr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_llrrrlrlrlllrl part_llrrrlrlrlllrr

theorem part_llrrrlrlrlll : start.l.l.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_llrrrlrlrllll part_llrrrlrlrlllr

theorem part_llrrrlrlrllrl : start.l.l.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd6c6b60db4da0db1b61ad4d9a6a1ce8d69ad0366d8db06da741b636c3669a9b36350e9d1ad36680b669b26b3646cb7386e44d5b4d21cad6b46d611aec760dd8ec0b9c6ccd61b366c1b9c4db21ce359b58366ce0dd3a26e7104ec7616d9c363726d0dce1b91b64da821b366c35b34359ac9b36435a6d1ad936a0d79c3b06f387605cb9d0dce0dd8e89ba710dc9a6b668dac369b0da826d8ec2da69b94d86b366c104
  decide +kernel

theorem part_llrrrlrlrllrrll : start.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlrlrllrrlrl : start.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3635d389ad43669ad4da0d9b1d8e8d9d83a71ce09b34e5d386e443669ac9acd9b06cb731b44d69ad20dd8ec1ba741d8ec366c6cd86cd8d9b03a746cd9b0d9b3601e9c3cc3b1d86cd8d9b0d9c6cd81d3a399b361b366c016b366c366cd8366c6cd86cd366c0d9b361ad9a1b34d359a0ec746b35a1e4e8ec746cd86c3674e3666c39c6cd80d1ce368d9b361ad6ce1b0435b361b5a1ad366c35b3606d68ec35b361b5a06cd8d9366c6cd8365cb670e5b3826cb7386e704395b7386c3b98f2082763a366b6635b306db1b60366b5b31ad9836d8db00b5ac7586ccd61d8e8d66c1ad6cd877386c136d9b0f4c21d38dad1d8399ce837c9c3b09bb1d8410
  decide +kernel

theorem part_llrrrlrlrllrrlrrl : start.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e9d0f4e0e9d1b3366c399b360738d9b361b366c03ce1e7074e399b361ccd9b039c6cd9b0d9b3600ce71b361ce366c1b36364d9b1b21b366c366cd8366c6c9b363641ce35ac366cd86cdce1b070dc6cd9b0d9b3608738d9b0e66cd8366c6cd86cd8d9b0366cd86cd9b06cd8d9366c6a0e71acd9a1ce366cd86c366cd66b0d6cd6035ac1cb68d9b361b37386c1c04e9c6d6c6b60db3607336b635b06da6d016b635b0d9b1a6cd8d0db1b61b36836d8dcc26ec6d8435b1ad86cd34d661b636c3599ac1cd9b361b6c7604db9c3738208
  decide +kernel

theorem part_llrrrlrlrllrrlrrr : start.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b4da37386d84da6c6ba744d6c8399d3a1b985b36635b30d9a6a6b4d0d6c6d86d35826b94d8d6cc6d61b3358763a359b04366c6cc9b3636646b4ba746cd8738d9c135974e39c3973820
  decide +kernel

theorem part_llrrrlrlrllrrlrr : start.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrrrlrlrllrrlrrl part_llrrrlrlrllrrlrrr

theorem part_llrrrlrlrllrrlr : start.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrrrlrlrllrrlrl part_llrrrlrlrllrrlrr

theorem part_llrrrlrlrllrrl : start.l.l.r.r.r.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrrrlrlrllrrll part_llrrrlrlrllrrlr

theorem part_llrrrlrlrllrrr : start.l.l.r.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b4da366cd86ccd9b03a746cd9a366cd80d99b361b3369b06d368db1c4da6d1b63621b34d9a356c9ab640da6d86ccda6c359b4d81d3a366cd86b66c06ccda6c3666d360da6d1b63709ad368dce1b610d9b361b366c1b4d8d9369b1b202
  decide +kernel

theorem part_llrrrlrlrllrr : start.l.l.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrrrlrlrllrrl part_llrrrlrlrllrrr

theorem part_llrrrlrlrllr : start.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrrrlrlrllrl part_llrrrlrlrllrr

theorem part_llrrrlrlrll : start.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llrrrlrlrlll part_llrrrlrlrllr

theorem part_llrrrlrlrlrll : start.l.l.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ad62d6c4
  decide +kernel

theorem part_llrrrlrlrlrlrl : start.l.l.r.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d3a359b361acd9b0366ccd9b340f51a6d0e71b3366c359b3606cd9b361b366c06cd9b0d9b360d69b4d8d436836b5876370d9b0ec761b3609e8d9b361ce366c11b7386c6d361b9c373839a6d036cd8d68d9b1b4da03566b2d1d1ad21b599b335837386e706cd86e74373a0e71b339986c1b50dab6687636c366c3b1b61b360e83d8f07b1d81acd3659a6b06cd8ed1d8ec278e9d10dc6ccd986c766b43b1d8743ad1d8ec20d6a1d3a356b34366c6e7136c86cd8f1d389b9c41d00
  decide +kernel

theorem part_llrrrlrlrlrlrrlll : start.l.l.r.r.r.l.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ee637381bb1b980f7386e6c0ee70db380359b3616b526d4b1d2cd1b36639c6cd82d9a69b363584d9a6cd85ab5988d5b34d1752752c0db1b9c1b36358d9b1b341d8dcc366c69b363507671ad1b36366c0d6cd86d9b06b2d9a683ccd3671ad06d9b0db360d6a81e70ed8d8366c6cd86cd8db86c0dce1b9c1b363668d9b1b3603b36366c366c6cd81b366c371b670d83669ac6cd8d9a0766c6cd1b36366c0d9b361b366c1accd9a6b006b335acc59ca6a0fa743ce81f63b07a7601b2cd358d69ad85ad49b4b1d2cd074ec366c66cd8c3c6c3b3366c1e70f383a8756cc3b1d843b1d86cd8cd9b1b41d8ec366c66cd8c1d9b1b38d983b361d9b06ad69a0ecd399b079c3ce0da80d5acc0
  decide +kernel

theorem part_llrrrlrlrlrlrrllr : start.l.l.r.r.r.l.r.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b7136c8d7636c26bb1d84374ec26e711ad6ce1b366c135b6373820e9d1ce366c39c6cd81ce8e66738d9b019b9c35b38366c6a6cd8d90dce1ae706d366c6a0c6d8dce0b66c6cd86cd8d9b04ec7616cd8d9b0d9b1b3608d9b361b366c1b36364d9b1b341b366c366cd8366c6c9b363641a0e5b34d36c9b1cb341bb1d83763b03b1d86cd9b187343763b06ec6d81d8ec366c66cd8d0ec761b366c680d5acc0
  decide +kernel

theorem part_llrrrlrlrlrlrrll : start.l.l.r.r.r.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_llrrrlrlrlrlrrlll part_llrrrlrlrlrlrrllr

theorem part_llrrrlrlrlrlrrlr : start.l.l.r.r.r.l.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d669b936358374e86e9d074e8d9b34c361bb1d83763b03b1d86cd8cd9b18763b0d9b36301ad436ad6686dc36e0d9b0f386e706e3666cc360e83e743ce07d3b07a74072cd34d6d1749cb1ac1ce8e719ce30e63ab668763b0e1d6a3b1d843a746cd8cd9b1874e8e719b36307669ccd83ce1d9b06b590eb3668763ce0e80d6b21e70f3b03599cb34d0d9b1e3b1d84dd3a21b3666cc363ad61d8ec31e8ec7610740
  decide +kernel

theorem part_llrrrlrlrlrlrrl : start.l.l.r.r.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrrrlrlrlrlrrll part_llrrrlrlrlrlrrlr

theorem part_llrrrlrlrlrlrrr : start.l.l.r.r.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x763b0db1b1b361b9c36e0d9b03b1d86cd366c366c6cd80d9b1b361b36366c1b4da35369b478e21b34d9b0d9b1b360d69b4d8d03b1d86d9b0dce0da6c36cd86e706d36074e8db86c6cd86d8db0d9b01b36366c37386c6cd8369b4763b0c6d93723d3b079d068366c6cd86cd8d9b06d368e64da6d1d8f080
  decide +kernel

theorem part_llrrrlrlrlrlrr : start.l.l.r.r.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrrrlrlrlrlrrl part_llrrrlrlrlrlrrr

theorem part_llrrrlrlrlrlr : start.l.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrrrlrlrlrlrl part_llrrrlrlrlrlrr

theorem part_llrrrlrlrlrl : start.l.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrrrlrlrlrll part_llrrrlrlrlrlr

theorem part_llrrrlrlrlrrl : start.l.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6da6d0dd3a0e9d1b4d6686d0dd3a1ba741d3a3669b3439c6d36680b5b35a366cd09ad6c6cd684763b0b5a6cd86e36366c139c5b35a35a6cd821b35366cd835a5b63709acb7386dc10d6cd9a35b3423b1d85b70db0d9b0db4da1b9c1b4da09d8ec2dc6c6cd86d8dc366c104
  decide +kernel

theorem part_llrrrlrlrlrrrll : start.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlrlrlrrrlrl : start.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d3635b26d90da6d1ae7136c839c6b58d6b06cd9b605ad8d6c3599ad30da6d1b35982738b6b1d613574e88d6c6b61b363366c6cd81b636c3599acc10d9b1b26cd8d91b9d0db82dc6cd61b39b04dcc6d1738d99ac366cd820e71b5b1ad60db4d6c06cdb366c35ce06d6c6b980746b635b0d699b3630da6b61accd698374ec26e744366cd86b9c1b36366c366c6cd81ad8d73836699b36366c07a8ec6d84e763b0826cdb86d8366e9d8373a02e746b3586cd9b06d936c874ec3599ad366c0e9d1acd660dce26dc410
  decide +kernel

theorem part_llrrrlrlrlrrrlrr : start.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d36371a4da6c6d8d88e6c6e16ce6c39b09b39b439b82e6d1acd61b8d9b043b1d85ad371b0dc6c7370db02366d8dc1b373a1b7016cd9ac3673836c9b90e746b366b41b8d9ac1b64db209b98db8e0b6c6c6cd86ce6c39b8369b410
  decide +kernel

theorem part_llrrrlrlrlrrrlr : start.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llrrrlrlrlrrrlrl part_llrrrlrlrlrrrlrr

theorem part_llrrrlrlrlrrrl : start.l.l.r.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrrrlrlrlrrrll part_llrrrlrlrlrrrlr

theorem part_llrrrlrlrlrrrr : start.l.l.r.r.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74e8d9b361b366c0d9b358d6b0366cd86cd9b06ad9369b47321b3358d6c9ad903a746cd9b0d9b3606cd6c6b606cd9b0d9b360da6d1cc9b4da3990d6cc6b586b64d9b1b202
  decide +kernel

theorem part_llrrrlrlrlrrr : start.l.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrrrlrlrlrrrl part_llrrrlrlrlrrrr

theorem part_llrrrlrlrlrr : start.l.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llrrrlrlrlrrl part_llrrrlrlrlrrr

theorem part_llrrrlrlrlr : start.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrrrlrlrlrl part_llrrrlrlrlrr

theorem part_llrrrlrlrl : start.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llrrrlrlrll part_llrrrlrlrlr

theorem part_llrrrlrlrr : start.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b2d4d96a366e9d0dd381b374e86e70135a6ad1b36c760d9b63a08d66b1d3a366cd30e6cd83a670e9d86cd336661b366cc1ad4ce09b3639c738766c38e7043996c9d8cb646ccdd8ec1ba740d99bb1b60dd3a026ad365a8d9b6361b36c6c11acd5a3b1d86cccd998738d99b306ad63361d8ec36666ccd9b03a746ccd983669b3466d304d9ac6d9ac3b360e70d9acd61d9b073820
  decide +kernel

theorem part_llrrrlrlr : start.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r (by decide +kernel) part_llrrrlrlrl part_llrrrlrlrr

theorem part_llrrrlrl : start.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l (by decide +kernel) part_llrrrlrll part_llrrrlrlr

theorem part_llrrrlrrl : start.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d68d935a6b46d9b035a6ad1ce386b358e9c6b40d69ad1ca6b4d68db06ad35a8e9d18d69ad1ce366c035b1b616cd68d6c26d8da2d9ad1b3611b36c6c366d8d82d7386c6da744dce21ad37326e504d9b1b3616cd8dce26e710d69b4d821b6368b5b1b44da6d16b636c2366d8da1ad685ad366c3672e63609b35a35b0b5a6cd86cd9b040
  decide +kernel
