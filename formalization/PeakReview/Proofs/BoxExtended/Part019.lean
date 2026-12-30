module

public import PeakReview.Proofs.BoxExtended.Part018

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7994 leaves, numbered 147278 through 155271 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lllllrrrlrlrll : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x792b792f245ab6e45ae9272e46d52a2791ba52b0
  decide +kernel

theorem pass_lllllrrrlrlrlrll : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x738e7439b0e5c9b436cc6d1d3872d9c358db1c0d99b363a34d9d1a356a0d65b26c69a8d99b31ae7186ccdc69cc6ad06b3634d43666b32d99387646a9b3365a6ad0ecc3560d6b19ab4a5cb598d1d550d6cc669ad98e8d1b1d48
  decide +kernel

theorem pass_lllllrrrlrlrlrlrl : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b5d26b91b0e8d74ba4e5d2361d0d6d36361d1ae5c9b46c3a0e95d2e90d9b1b4db0d6cd81b370d9c6cd681b2d6c936c746b58ec81d35a3a7435a5ad935072f24f1766238d6972d935479541ccd8d6c35a3563666b46ac3556b4cd0e9356a711cd8d6e0dc6e0d9e1b8ec1b8dc0e719b93a3a703c5d89cb91b1cb6639635b26c359996cb340d6b86b1b4e1b334d9a1ace86ad4d8d072ea92e54e9749cb91c6b52d6cc6a3aa1aea46ad4e2d40
  decide +kernel

theorem pass_lllllrrrlrlrlrlrrl : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e33a74738339cb661cda1ad8d99acd835b1ae701b39836674e8d866b5cc635b530f2743599cce31b2d46b6635a835c0da6738cd9b47383686cce6674e8e61b0369ad874e8735ae06d686cb64d9b1b35838e974c7506b4d4e9d0dac8d3556b35354711ce3369ad87383a39b1b361b3706cb64e71b381b335974c0e65ad8d4e7071ad8d6369c35732340
  decide +kernel

theorem pass_lllllrrrlrlrlrlrrr : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x73398db86e1b39c37039c6c6d9b836e0e71b8e86ce700e6e1b1b4d86d8d6c39c366d86cdb06e3701b3636c6d86cd68eb41ce367606d8e8eb1d0e71ce8036733986b3671b8e06b4d96e30d99b370d8d9a6c03666e3670e6e0db06b72e446ccd9d1b4e8738e781b9720d6e521ad99b4e0ed3634359ce38d726c1d980
  decide +kernel

theorem pass_lllllrrrlrlrlrlrr : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r.r pass_lllllrrrlrlrlrlrrl pass_lllllrrrlrlrlrlrrr

theorem pass_lllllrrrlrlrlrlr : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r pass_lllllrrrlrlrlrlrl pass_lllllrrrlrlrlrlrr

theorem pass_lllllrrrlrlrlrl : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l pass_lllllrrrlrlrlrll pass_lllllrrrlrlrlrlr

theorem pass_lllllrrrlrlrlrrl : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cb6b912e5b9493666cd363687646b969ad1b0ec83635b1c6c9ca5cda39c36c368d5b8d91c6b9235d2546e550d96e5523556ac95a8d9ccd87661ad99b0ea1b63b0d6d1d0764ba4e97486ccd9c339b1b1ad1acd6835ac5a8da5ad8e872d437169ca5ad38d99ac8d506ccd99aad4996ccd663346d41ab2d59356a34d4372da928eb4aa4dad92d1c4
  decide +kernel

theorem pass_lllllrrrlrlrlrrrl : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e4bc935ad748e1d1add2e91c238d96c972a6d935b1b8d8d720e36c750e5d48e556d3638d9353547172870
  decide +kernel

theorem pass_lllllrrrlrlrlrrrrl : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b370e39c6c6d83a6b51d3c86ab5a469aad9a9ca8e2371d68dad071b5b0e72d9836c9b359ad039b81d3a3a7435a9ad474e838e6c66e38d1ae2e946d8bc71cd870d972d3a21aab999ca72a1c839725ca9b39ad82d9c39748d5ac95ca0
  decide +kernel

theorem pass_lllllrrrlrlrlrrrrr : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cf0f0dc6e0dd173b0e0d9c6cb71c3c87363b0d6738dc1d981ba51b36371c731cb643666cd87363635b0e6d871cd8d80dacb96906e94b72d2e5b491c0f1c6e70da1b6c36d836cd87366d01d3a3636cd87371b81adc6b481b8ec366b475839c6cec0e975272f10da6c6d8d9b073398e3666ce1b339b01b366b43666b4da06b4e5a3666c72d90d9a6cd86ce359b3803a5729b1b36371b835b88d99cd39b0da1ad90d9b3986b99b06b3666ce0ecd80dad92ec900dcb6e44f2365b65ac890
  decide +kernel

theorem pass_lllllrrrlrlrlrrrr : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r pass_lllllrrrlrlrlrrrrl pass_lllllrrrlrlrlrrrrr

theorem pass_lllllrrrlrlrlrrr : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.r pass_lllllrrrlrlrlrrrl pass_lllllrrrlrlrlrrrr

theorem pass_lllllrrrlrlrlrr : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r pass_lllllrrrlrlrlrrl pass_lllllrrrlrlrlrrr

theorem pass_lllllrrrlrlrlr : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.l.r.l.r pass_lllllrrrlrlrlrl pass_lllllrrrlrlrlrr

theorem pass_lllllrrrlrlrl : extended.l.l.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.l.r.l pass_lllllrrrlrlrll pass_lllllrrrlrlrlr

theorem pass_lllllrrrlrlrr : extended.l.l.l.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1abb31d1d98e87663a3b31d06c3b23667663a3b313b317662361d90d762eb139762361d986aecc5d989d8ba91b0ecc0dd2e90
  decide +kernel

theorem pass_lllllrrrlrlr : extended.l.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.l.r pass_lllllrrrlrlrl pass_lllllrrrlrlrr

theorem pass_lllllrrrlrl : extended.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.l pass_lllllrrrlrll pass_lllllrrrlrlr

theorem pass_lllllrrrlrrl : extended.l.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b2f25cb649b2d6c9ce36c741e5e483c8d99af12d6d7224d9ce39b07646b6789b371c1b97483a0f92879070
  decide +kernel

theorem pass_lllllrrrlrrrll : extended.l.l.l.l.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b396dc89e46d8b9f13c8f16dc272db104f20
  decide +kernel

theorem pass_lllllrrrlrrrlrll : extended.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ce39b46cd7380e71b639b40e746b9c70ee21e3b0d6b61e66035b31b63399cec1c1ae63699b3c70da06cd6c39e1b86e70736b60e39e1b680dc71b70db81e3371b83a37386e1b9371b81e8ce6d1d3a00371d1ad9b0e86ce35b361d074ba4e97486ce371ce0f1e1cdce06ce6e81b4da3636c6d686db20366d86d8e67381ce36e1b60d9ba3740da6d1b4735a39b4371ccda1b8d9b6003969e46d2db5127338e71bc0d9736c3835c9b471b35b0d6c6b60db2d906b6ce369100
  decide +kernel

theorem pass_lllllrrrlrrrlrlr : extended.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ce369b703d1ba1b6c39ad80db1b61b61b366c371b36c0d9b386cd8e71adc00
  decide +kernel

theorem pass_lllllrrrlrrrlrl : extended.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l pass_lllllrrrlrrrlrll pass_lllllrrrlrrrlrlr

theorem pass_lllllrrrlrrrlrr : extended.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8e371bc0e6d1736c36c0e6cd873639b1b39e01b7921cd6c3a72e71c0dc9b38d672e406ba4d9c6b670e838d9b386cd8dc6c6e1b2dc41b940
  decide +kernel

theorem pass_lllllrrrlrrrlr : extended.l.l.l.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.r.r.l.r pass_lllllrrrlrrrlrl pass_lllllrrrlrrrlrr

theorem pass_lllllrrrlrrrl : extended.l.l.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.r.r.l pass_lllllrrrlrrrll pass_lllllrrrlrrrlr

theorem pass_lllllrrrlrrrr : extended.l.l.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1d3a3b9372387643a747726c68e8370
  decide +kernel

theorem pass_lllllrrrlrrr : extended.l.l.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.r.r pass_lllllrrrlrrrl pass_lllllrrrlrrrr

theorem pass_lllllrrrlrr : extended.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r.r pass_lllllrrrlrrl pass_lllllrrrlrrr

theorem pass_lllllrrrlr : extended.l.l.l.l.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l.r pass_lllllrrrlrl pass_lllllrrrlrr

theorem pass_lllllrrrl : extended.l.l.l.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.l pass_lllllrrrll pass_lllllrrrlr

theorem pass_lllllrrrrllllll : extended.l.l.l.l.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b638db470db1c6d8e0ec5d89d8bb10d9cc6c6cd8d69cb981acd98e39c61b3636366e1b366836c71b363606ce398d68d99b2e6356835b1ac6c732399a6c6cce66c6b41b3636366680d99d8b4ed36a19a8e969da98b40ec5a6dc38d1d2bcc5a1aad64d5aa1ccd0
  decide +kernel

theorem pass_lllllrrrrlllllr : extended.l.l.l.l.l.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1d8bb13b17623a5d2762e90e71b4da1b39c6c1b35a6ad41ab4d5a8d8d91ce366c35ac39c6b4d5b20d69ab46c6c86b935c8da8d69b1d386b34d69a0d6ad4da8356a6c69a8da6c6cd8738d399cc1ccd5b26ad41ab5368d8d40d9cb4ec5a3574a0ec5762d1d2ba51ab53a86c8
  decide +kernel

theorem pass_lllllrrrrlllll : extended.l.l.l.l.l.r.r.r.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.l.l.l.l pass_lllllrrrrllllll pass_lllllrrrrlllllr

theorem pass_lllllrrrrllllr : extended.l.l.l.l.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b7239789cbc435e1b2c6cdb0d99a1ce36d836d1c68d9c736c1b638e40e6d4d5cb40d9caf146ea1c8f25cbc4e71e381b370e5c8e71b360d99b35b06d336473366d83666d8c06e3969cb478b4ec66a072b94f15e2d0d5ac9ab543660
  decide +kernel

theorem pass_lllllrrrrllll : extended.l.l.l.l.l.r.r.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.l.l.l pass_lllllrrrrlllll pass_lllllrrrrllllr

theorem pass_lllllrrrrlllr : extended.l.l.l.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x78bc4f17623b1762798bb310
  decide +kernel

theorem pass_lllllrrrrlll : extended.l.l.l.l.l.r.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.l.l pass_lllllrrrrllll pass_lllllrrrrlllr

theorem pass_lllllrrrrllrlll : extended.l.l.l.l.l.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x738e70e746c366c6cd0d9b61b36c1cdb0d9b6074db0da6b5839d1cdb01b663723731b435b4c6b661b6636a039c6c738d86b361ccd9b43968d9cd86b98359ad9a1b331ad6c35a83699b4e1b64ce980
  decide +kernel

theorem pass_lllllrrrrllrllrl : extended.l.l.l.l.l.r.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b69c35ad30dcc743667334da1ad66b1b06d98db20e66c74e39835b1ace661b369ab41b63346cd8d9b3583699a1b36399b1b2d0d6ad4d83996359ad1ad69b06ccb072d934d6cc68d699a96b5340
  decide +kernel

theorem pass_lllllrrrrllrllrr : extended.l.l.l.l.l.r.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6ce6d0e66cd836c6d8359b35a1b3359ad06d8dac0da6d1ce1b66368e9c0e6d86cdcc1b4e66ce0d9ccd9b01b636c39b46cd6c06ce6730d6ce360d69b8d8d9c1ada6c6c0db1ad686cd68d6ccd806d339c6e3706d0da66cce71b0d8396b58e1ad6983667331b1b370e70d9b86d83673306b66335a6c7386cd3661ad606ccdc66ce1b0d96cce663600
  decide +kernel

theorem pass_lllllrrrrllrllr : extended.l.l.l.l.l.r.r.r.r.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.l.r.l.l.r pass_lllllrrrrllrllrl pass_lllllrrrrllrllrr

theorem pass_lllllrrrrllrll : extended.l.l.l.l.l.r.r.r.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.l.l.r.l.l pass_lllllrrrrllrlll pass_lllllrrrrllrllr
